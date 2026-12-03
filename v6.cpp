#include <bits/stdc++.h>
using namespace std;

using ll = long long;

constexpr ll MOD = 1030307;
constexpr ll P1 = 998244353;
constexpr ll P2 = 1004535809;
constexpr ll ROOT = 3;

template<ll mod> ll modpow(ll a, ll b) {
    ll res = 1;
    while(b > 0) {
        if(b & 1) res = res * a % mod;
        a = a * a % mod;
        b >>= 1;
    }
    return res;
}

const ll INV_P1 = modpow<P2>(P1, P2 - 2);

template<ll mod> void ntt(vector<ll>& a, bool invert = false) {
    int n = a.size();
    int j = 0;
    for(int i = 1; i < n; i++) {
        int bit = n >> 1;

        while(j & bit) {
            j ^= bit;
            bit >>= 1;
        }

        j ^= bit;

        if(i < j) {
            swap(a[i], a[j]);
        }
    }

    static vector<ll> rt{0, 1}, irt{0, 1};
    if((int)rt.size() < n) {
        int old = rt.size();
        rt.resize(n); irt.resize(n);
        for(int half = old; half < n; half *= 2) {
            ll wlen = modpow<mod>(ROOT, (mod - 1) / (2 * half));
            ll iwlen = modpow<mod>(wlen, mod - 2);
            for(int t = 0; t < half; t++) {
                rt[half + t] = (t & 1) ? rt[half + t - 1] * wlen % mod : rt[half / 2 + t / 2];
                irt[half + t] = (t & 1) ? irt[half + t - 1] * iwlen % mod : irt[half / 2 + t / 2];
            }
        }
    }
    const vector<ll>& w = invert ? irt : rt;

    for(int length = 2; length <= n; length *= 2) {
        int half = length / 2;

        for(int i = 0; i < n; i += length) {
            for(int j = i; j < i + half; j++) {
                ll u = a[j];
                ll v = a[j + half] * w[half + j - i] % mod;

                a[j] = u + v < mod ? u + v : u + v - mod;
                a[j + half] = u - v >= 0 ? u - v : u - v + mod;
            }
        }
    }

    if(invert) {
        ll inv_n = modpow<mod>(n, mod - 2);

        for(int i = 0; i < n; i++) {
            a[i] = a[i] * inv_n % mod;
        }
    }
}

vector<ll> convolution(const vector<ll>& a, const vector<ll>& b, ll mod, ll limit = -1) {
    if(a.empty() or b.empty()) return {};
    ll result_len;
    if(limit == -1) result_len = a.size() + b.size() - 1;
    else result_len = min(static_cast<ll>(a.size() + b.size() - 1), limit);

    if(a.size() * b.size() <= 4096) {
        vector<ll> c;
        for(int i = 0; i < result_len; i++) c.push_back(0);

        for(int i = 0; i < a.size(); i++) {
            for(int j = 0; j < min(static_cast<ll>(b.size()), result_len - i); j++) {
                c[i + j] = (c[i + j] + a[i] * b[j]) % mod;
            }
        }
        return c;
    }

    ll a_len = min((ll)a.size(), result_len);
    ll b_len = min((ll)b.size(), result_len);

    int n = 1;
    while (n < a_len + b_len - 1) n *= 2;

    vector<ll> A1(n, 0), B1(n, 0);
    for (int i = 0; i < a_len; i++) A1[i] = (a[i] % mod + mod) % mod;
    for (int i = 0; i < b_len; i++) B1[i] = (b[i] % mod + mod) % mod;

    vector<ll> A2 = A1;
    vector<ll> B2 = B1;
    ntt<P1>(A1);
    ntt<P1>(B1);
    ntt<P2>(A2);
    ntt<P2>(B2);

    for(int i = 0; i < n; i++) {
        A1[i] = A1[i] * B1[i] % P1;
        A2[i] = A2[i] * B2[i] % P2;
    }
    ntt<P1>(A1, true);
    ntt<P2>(A2, true);

    vector<ll> result;
    for(int i = 0; i < result_len; i++) {
        ll k = ((A2[i] - A1[i]) % P2 + P2) % P2 * INV_P1 % P2;
        ll x = (A1[i] + P1 % mod * k) % mod;
        result.push_back(x % mod);
    }
    return result;
}

template<ll mod> vector<ll> inv(const vector<ll>& a, int n) {
    vector<ll> b;
    b.push_back(modpow<mod>(a[0], mod - 2));
    int m = 1;
    while(m < n) {
        m *= 2;
        vector<ll> minusab, tmp;
        tmp = convolution(a, b, mod, m);
        for(ll x : tmp) minusab.push_back(mod - x);
        minusab[0]  = (minusab[0] + 2) % mod;
        b = convolution(b, minusab, mod, m);
    }
    vector<ll> result;
    for(int i = 0; i < n; i++) result.push_back(b[i]);
    return result;
}

template<ll mod> pair<vector<ll>, vector<ll>> divmod(const vector<ll>& f, const vector<ll>& g) {
    int n = f.size() - 1;
    int m = g.size() - 1;
    int k = n - m + 1;

    if(n < m) return {{0}, f};

    vector<ll> fR = f, gR = g, gRmi1, qR, q, gq, r;
    reverse(fR.begin(), fR.end());
    reverse(gR.begin(), gR.end());
    gRmi1 = inv<mod>(gR, k);
    qR = convolution(fR, gRmi1, mod, k);
    q = qR;
    reverse(q.begin(), q.end());
    gq = convolution(g, q, mod, m);
    for(int i = 0; i < m; i++) {
        ll gqi = (i < (int)gq.size()) ? gq[i] : 0;
        r.push_back(((f[i] - gqi) % mod + mod) % mod);
    }
    while (r.size() > 1 && r.back() == 0) r.pop_back();

    return {q, r};
}

void build(vector<vector<ll>>& tree, const vector<ll>& xs, ll node, ll l, ll r, ll mod) {
    if(l == r) {
        tree[node] = {((-xs[l] % mod) + mod) % mod, 1};
        return;
    }
    ll mid = (l + r) / 2;
    build(tree, xs, 2 * node, l, mid, mod);
    build(tree, xs, 2 * node + 1, mid + 1, r, mod);
    tree[node] = convolution(tree[2 * node], tree[2 * node + 1], mod);
}

vector<ll> xs;
template<ll mod> void evaluate(vector<vector<ll>>& tree, const vector<ll>& f, ll node, ll l, ll r, vector<ll>& out) {
    if(r - l + 1 <= 64) {
        for(ll p = l; p <= r; p++) {
            ll res = 0, x = (xs[p] % MOD + MOD) % MOD;
            for(int i = (int)f.size() - 1; i >= 0; i--) {
                res = (res * x + f[i]) % MOD;
            }
            out[p] = res;
        }
        return;
    }
    auto [q, rem] = divmod<mod>(f, tree[node]);
    ll mid = (l + r) / 2;
    evaluate<mod>(tree, rem, 2 * node, l, mid, out);
    evaluate<mod>(tree, rem, 2 * node + 1, mid + 1, r, out);
}

int main() {
    ios_base::sync_with_stdio(false);
    cin.tie(NULL);
    
    int n;
    cin >> n;
    vector<ll> f;
    for(int i = 0; i <= n; i++) {
        ll tmp;
        cin >> tmp;
        f.push_back(tmp);
    }

    int k;
    cin >> k;
    for(int i = 0; i < k; i++) {
        ll tmp;
        cin >> tmp;
        xs.push_back(tmp);
    }

    vector<vector<ll>> tree(4 * k);
    build(tree, xs, 1, 0, k - 1, MOD);

    vector<ll> out(k);
    evaluate<MOD>(tree, f, 1, 0, k - 1, out);

    for(ll x : out) cout << x <<'\n';
}
