// Exact leading-principal fraction-free elimination in Z[sqrt(2),sqrt(3)].
// g++ -O2 -std=c++17 bareiss.cpp -lgmpxx -lgmp -o bareiss
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = mpz_class;
using K2 = std::array<Z,2>;
using K4 = std::array<Z,4>;
using Clock = std::chrono::steady_clock;

K2 mul2(const K2 &v,const K2 &w) {
    Z ac=v[0]*w[0], bd=v[1]*w[1];
    return {ac+2*bd,(v[0]+v[1])*(w[0]+w[1])-ac-bd};
}

K4 mul(const K4 &v,const K4 &w) {
    K2 a={v[0],v[1]}, b={v[2],v[3]}, c={w[0],w[1]}, d={w[2],w[3]};
    K2 ac=mul2(a,c), bd=mul2(b,d), t=mul2({a[0]+b[0],a[1]+b[1]},
                                              {c[0]+d[0],c[1]+d[1]});
    return {ac[0]+3*bd[0],ac[1]+3*bd[1],t[0]-ac[0]-bd[0],t[1]-ac[1]-bd[1]};
}

struct Inverse { K4 adj; Z norm; };

Inverse inverse_data(const K4 &x) {
    K2 a={x[0],x[1]}, b={x[2],x[3]}, aa=mul2(a,a),bb=mul2(b,b);
    K2 partial={aa[0]-3*bb[0],aa[1]-3*bb[1]}, conj={partial[0],-partial[1]};
    Z norm=partial[0]*partial[0]-2*partial[1]*partial[1];
    if (!norm) throw std::runtime_error("zero pivot");
    K2 ac=mul2(a,conj), bc=mul2(b,conj);
    return {{ac[0],ac[1],-bc[0],-bc[1]}, norm};
}

K4 divide_exact(const K4 &x,const Inverse &divisor) {
    K4 out=mul(x,divisor.adj);
    for (Z &z:out) {
        if (!mpz_divisible_p(z.get_mpz_t(),divisor.norm.get_mpz_t()))
            throw std::runtime_error("nonintegral Bareiss quotient");
        mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),divisor.norm.get_mpz_t());
    }
    return out;
}

size_t bits(const Z &z) {return z==0 ? 0 : mpz_sizeinbase(z.get_mpz_t(),2);}
size_t maxbits(const K4 &x) {
    size_t out=0;
    for (auto &v:x) out=std::max(out,bits(v));
    return out;
}

// Enclose the fully expanded physical pivot after the same diagonal congruence
// used by the independent interval replay. Endpoints use the divisor 2^32.
std::pair<Z,Z> normalized_interval(K4 top,Z den,int scale) {
    if (den < 0) { den=-den; for (Z &v:top) v=-v; }
    if (!den) throw std::runtime_error("zero physical denominator");
    Z unit=Z(1)<<128, lo=top[0]*unit, hi=lo;
    const int radicands[]={2,3,6};
    for (int i=1;i<4;i++) {
        Z arg=Z(radicands[i-1])<<256, root;
        mpz_sqrt(root.get_mpz_t(),arg.get_mpz_t());
        lo+=top[i]*root; hi+=top[i]*root;
        if (top[i]<0) lo+=top[i]; else hi+=top[i];
    }
    int exp=128+2*scale-32;
    if (exp >= 0) den <<= exp;
    else {lo <<= -exp; hi <<= -exp;}
    mpz_fdiv_q(lo.get_mpz_t(),lo.get_mpz_t(),den.get_mpz_t());
    mpz_cdiv_q(hi.get_mpz_t(),hi.get_mpz_t(),den.get_mpz_t());
    if (lo <= 0 || lo > hi) throw std::runtime_error("unresolved expanded pivot");
    return {lo,hi};
}

int main(int argc,char **argv) {
    if (argc != 3) throw std::runtime_error("usage: bareiss BLOCK.hex ORDER");
    std::ifstream src(argv[1]);
    int available, n=std::stoi(argv[2]);
    std::string d;
    src >> available >> d;
    if (!src || n<1 || n>available) throw std::runtime_error("invalid block order");
    Z den(d,16);
    std::vector<int> scales(available);
    for (int &h:scales) src >> h;
    std::vector<std::vector<K4>> a(n);
    for(int i=0;i<n;i++) {
        a[i].resize(i+1);
        for(int j=0;j<=i;j++) for(Z &v:a[i][j]) {
            std::string s; src >> s;
            if (!src) throw std::runtime_error("truncated block");
            v.set_str(s,16);
        }
    }
    K4 previous={1,0,0,0};
    auto start=Clock::now();
    std::cout << "order determinant_max_bits pivot_numerator_max_bits pivot_denominator_bits normalized_lo normalized_hi seconds\n";
    for(int k=0;k<n;k++) {
        K4 pivot=a[k][k];
        auto ip=inverse_data(previous);
        K4 ratio=mul(pivot,ip.adj);
        Z bottom=ip.norm*den, content=bottom;
        for(const Z &v:ratio) mpz_gcd(content.get_mpz_t(),content.get_mpz_t(),v.get_mpz_t());
        mpz_divexact(bottom.get_mpz_t(),bottom.get_mpz_t(),content.get_mpz_t());
        for(Z &v:ratio) mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),content.get_mpz_t());
        auto [lo,hi]=normalized_interval(ratio,bottom,scales[k]);
        std::cout << k+1 << ' ' << maxbits(pivot) << ' ' << maxbits(ratio) << ' ' << bits(bottom)
                  << ' ' << lo << ' ' << hi << ' ' << std::chrono::duration<double>(Clock::now()-start).count() << std::endl;
        for(int i=k+1;i<n;i++) for(int j=k+1;j<=i;j++) {
            K4 t=mul(pivot,a[i][j]), cross=mul(a[i][k],a[j][k]);
            for(int x=0;x<4;x++) t[x]-=cross[x];
            a[i][j]=(k ? divide_exact(t,ip) : t);
        }
        previous=std::move(pivot);
    }
}
