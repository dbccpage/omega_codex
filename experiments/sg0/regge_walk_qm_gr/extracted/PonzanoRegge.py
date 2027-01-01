"""3D Euclidean Ponzano-Regge local benchmark; spins are doubled integers.
No external packages required for the main checks. Optional SymPy cross-check.
"""
from fractions import Fraction as Q
from math import factorial as f, prod, sqrt, acos, cos, pi
from random import Random


def tri(a, b, c):
    return min(a,b,c) >= 0 and (a+b+c)%2 == 0 and abs(a-b) <= c <= a+b


def delta2(a, b, c):
    if not tri(a,b,c):
        return Q(0)
    return Q(f((a+b-c)//2)*f((a-b+c)//2)*f((-a+b+c)//2),
             f((a+b+c)//2+1))


def faces(a,b,c,d,e,f):
    return ((a,b,c),(a,e,f),(d,b,f),(d,e,c))


def racah(a,b,c,d,e,g):
    """Racah sum, excluding the four square-root triangle factors."""
    ts = faces(a,b,c,d,e,g)
    if not all(tri(*t) for t in ts):
        return Q(0)
    q = [sum(t)//2 for t in ts]
    p = [(a+b+d+e)//2,(a+c+d+g)//2,(b+c+e+g)//2]
    return sum((Q((-1)**z*f(z+1),
                  prod(f(z-i) for i in q)*prod(f(i-z) for i in p))
                for z in range(max(q),min(p)+1)), Q(0))


def sixj_parts(*t):
    """The exact 6j is coefficient * sqrt(radicand)."""
    return racah(*t), prod(delta2(*v) for v in faces(*t))


def W(j,x):
    """{j j x; j j j} with ordinary INTEGER spins; rational exactly."""
    if not 0 <= x <= 2*j:
        return Q(0)
    return delta2(2*j,2*j,2*j)*delta2(2*j,2*j,2*x)*racah(2*j,2*j,2*x,2*j,2*j,2*j)


def boundary_faces(b):
    ab,bc,ac,ad,bd,cd,ae,be,ce = b
    return ((ab,ad,bd),(bc,bd,cd),(ac,ad,cd),
            (ab,ae,be),(bc,be,ce),(ac,ae,ce))


def move23(b):
    """Compare amplitudes after factoring out their common boundary radical.
    Vertices ABC form shared face; D,E are the apices. Internal edge DE=x.
    Boundary order AB,BC,AC,AD,BD,CD,AE,BE,CE.
    """
    if not all(tri(*t) for t in boundary_faces(b)):
        raise ValueError("inadmissible boundary")
    ab,bc,ac,ad,bd,cd,ae,be,ce = b
    lhs = delta2(ab,bc,ac)*racah(ab,bc,ac,cd,ad,bd)*racah(ab,bc,ac,ce,ae,be)
    rhs = Q(0)
    for x in range(min(ad+ae,bd+be,cd+ce)+1):
        ds = delta2(ad,ae,x)*delta2(bd,be,x)*delta2(cd,ce,x)
        if not ds:
            continue
        assert (sum(b)+x)%2 == 0
        rhs += ((-1)**((sum(b)+x)//2)*(x+1)*ds
                *racah(ab,bd,ad,x,ae,be)
                *racah(bc,cd,bd,x,be,ce)
                *racah(ac,cd,ad,x,ae,ce))
    return lhs,rhs


def asymptotic(j):
    l = j+0.5
    V = l**3/(6*sqrt(2))
    scale = sqrt(12*pi*V)
    exact = float(W(j,j))
    leading = cos(6*l*acos(-1/3)+pi/4)/scale
    return exact,leading,scale*abs(exact-leading)


def main():
    if not __debug__:
        raise RuntimeError("Benchmark requires assertions. Run without -O.")
    for j in range(13):
        assert W(j,j)**2 == sum((-1)**(3*j+x)*(2*x+1)*W(j,x)**3
                                for x in range(2*j+1))
        assert move23((2*j,)*9)[0] == move23((2*j,)*9)[1]
    print("13 equilateral cases: exact")
    rng = Random(38)
    fixtures = []
    while len(fixtures)<100:
        b = tuple(rng.randrange(7) for _ in range(9))
        if all(tri(*t) for t in boundary_faces(b)):
            fixtures.append(b)
    for b in fixtures:
        l,r = move23(b)
        assert l==r, (b,l,r)
    print("100 seeded admissible mixed boundary cases: exact")
    print("Mixed fixtures (doubled spins; normalized rational amplitude):")
    for b in fixtures[:5]:
        print(b, move23(b)[0])
    for j in (1,2,3,4,5):
        print("j, W, W^2:", j,W(j,j),W(j,j)**2)
    print("j, exact, leading asymptotic, envelope-normalized error:")
    for j in (5,10,20,40,80,160,320):
        print(j, *asymptotic(j))
    try:
        from sympy import Rational, sqrt as rsqrt
        from sympy.physics.wigner import wigner_6j
    except ImportError:
        print("Optional independent SymPy check skipped")
        return
    def rat(q):
        return Rational(q.numerator,q.denominator)
    for j in range(13):
        for x in range(2*j+1):
            assert rat(W(j,x)) == wigner_6j(j,j,x,j,j,j)
    print("169 individual equilateral-family 6j values match SymPy")
    def sw(*t):
        try:
            return wigner_6j(*(Rational(k,2) for k in t))
        except ValueError:
            return 0
    from sympy import simplify
    for b in fixtures:
        ab,bc,ac,ad,bd,cd,ae,be,ce=b
        l,r=move23(b)
        radical=rsqrt(rat(prod(delta2(*t) for t in boundary_faces(b))))
        assert simplify(rat(l)*radical-sw(ab,bc,ac,cd,ad,bd)*sw(ab,bc,ac,ce,ae,be))==0
        sym_rhs=0
        for x in range(min(ad+ae,bd+be,cd+ce)+1):
            if not all(tri(*t) for t in ((ad,ae,x),(bd,be,x),(cd,ce,x))):
                continue
            sym_rhs+=(-1)**((sum(b)+x)//2)*(x+1)*sw(ab,bd,ad,x,ae,be)*sw(bc,cd,bd,x,be,ce)*sw(ac,cd,ad,x,ae,ce)
        assert simplify(rat(r)*radical-sym_rhs)==0
    print("100 mixed full 2-side and 3-side amplitudes match SymPy")


if __name__ == "__main__":
    main()
