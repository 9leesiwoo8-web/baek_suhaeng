MOD = 1030307
P1 = 998244353
P2 = 1004535809
ROOT = 3
INV_P1 = pow(P1, -1, P2)

def ntt(a, mod, invert=False):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2

    while length <= n:
        wlen = pow(ROOT, (mod - 1) // length, mod)
        if invert:
            wlen = pow(wlen, mod - 2, mod)
        half = length // 2
        for i in range(0, n, length):
            w = 1
            for j in range(i, i + half):
                u = a[j]
                v = a[j + half] * w % mod
                a[j] = (u + v) % mod
                a[j + half] = (u - v) % mod
                w = w * wlen % mod
        length *= 2
    if invert:
        inv_n = pow(n, mod - 2, mod)
        for i in range(n):
            a[i] = a[i] * inv_n % mod
    return a

def convolution(a, b, mod, limit=None):
    if not a or not b: return []
    if limit is None: limit = len(a) + len(b) - 1
    result_len = min(len(a) + len(b) - 1, limit)

    a = a[:result_len]
    b = b[:result_len]

    if len(a) * len(b) <= 4096:
        c = [0] * result_len
        for i in range(len(a)):
            for j in range(min(len(b), result_len - i)):
                c[i + j] = (
                    c[i + j] + a[i] * b[j]
                ) % mod
        return c
    
    n = 1
    while n < len(a) + len(b) - 1: n *= 2
    A1 = [x % mod for x in a] + [0] * (n - len(a))
    B1 = [x % mod for x in b] + [0] * (n - len(b))

    A2 = A1[:]
    B2 = B1[:]
    ntt(A1, P1)
    ntt(B1, P1)
    ntt(A2, P2)
    ntt(B2, P2)
    for i in range(n):
        A1[i] = A1[i] * B1[i] % P1
        A2[i] = A2[i] * B2[i] % P2
    ntt(A1, P1, True)
    ntt(A2, P2, True)

    result = []
    for i in range(result_len):
        x = A1[i] + P1 * ((A2[i] - A1[i]) * INV_P1 % P2)
        result.append(x % mod)
    return result

def inv(a: list, n: int, mod: int) -> list:
    b = [pow(a[0], mod - 2, mod)]
    m = 1
    while m < n:
        m *= 2
        minusab = [mod - x for x in convolution(a[:m], b, mod, m)]
        minusab[0] += 2
        b = convolution(b, minusab, mod, m)
    return b[:n]

def divmod(f: list, g: list, mod: int) -> tuple[list, list]:
    n = len(f) - 1
    m = len(g) - 1
    k = n - m + 1

    if n < m:
        return [0], f[:]
    
    fR = f[::-1]
    gR = g[::-1]
    gRmi1 = inv(gR, k, mod)

    qR = convolution(fR[:k], gRmi1, mod, k)
    q = qR[::-1]

    gq = convolution(g, q, mod, m)
    r = [(f[i] - gq[i]) % mod for i in range(m)]
    
    return q, r

def build(tree: list, xs: list, node: int, l: int, r: int, mod: int):
    if l == r:
        tree[node] = [(-xs[l]) % mod, 1]
        return
    mid = (l + r) // 2
    build(tree, xs, 2 * node, l, mid, mod)
    build(tree, xs, 2 * node + 1, mid + 1, r, mod)
    tree[node] = convolution(tree[2 * node], tree[2 * node + 1], mod)

def evaluate_all(tree: list, f: list, node: int, l: int, r: int, out: list, mod: int):
    _, rem = divmod(f, tree[node], mod)
    if l == r:
        out[l] = rem[0]
        return
    mid = (l + r) // 2
    evaluate_all(tree, rem, 2 * node, l, mid, out, mod)
    evaluate_all(tree, rem, 2 * node + 1, mid + 1, r, out, mod)

N = int(input())
f = list(map(int, input().split()))
K = int(input())
xs = list(map(int, input().split()))

tree = [[] for _ in range(4 * K)]
build(tree, xs, 1, 0, K - 1, MOD)

out = [0] * K
evaluate_all(tree, f, 1, 0, K - 1, out, MOD)

for x in out:
    print(x)
