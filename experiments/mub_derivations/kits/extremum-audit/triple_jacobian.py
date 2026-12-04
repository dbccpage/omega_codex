"""Gauge-fixed Laurent equations for triples at the isolated product representative."""
import argparse
from itertools import permutations, product
from pathlib import Path
import sys


def exact_zero(exponents, constant=0):
    # Phi_12(X) = X^4-X^2+1. Reduce the integer sums before specialization.
    coeff = [0]*12
    coeff[0] = -constant
    for e in exponents:
        coeff[e%12] += 1
    for i in range(11,3,-1):
        coeff[i-2] += coeff[i]
        coeff[i-4] -= coeff[i]
    if any(coeff[:4]):
        raise ValueError("equation fails in Z[zeta_12]")


def minor_det(matrix, prime):
    matrix = [row[:] for row in matrix]
    det = 1
    for i in range(len(matrix)):
        j = next((j for j in range(i,len(matrix)) if matrix[j][i]%prime),None)
        if j is None:
            return 0
        if i != j:
            matrix[i],matrix[j] = matrix[j],matrix[i]
            det = -det
        pivot = matrix[i][i] % prime
        det = det*pivot % prime
        for j in range(i+1,len(matrix)):
            multiple = matrix[j][i]*pow(pivot,-1,prime) % prime
            for k in range(i+1,len(matrix)):
                matrix[j][k] = (matrix[j][k] - multiple*matrix[i][k])%prime
    return det


def check(prime, rank_engine):
    # Reduce a primitive 12th root at a split prime. All test points and
    # derivatives lift to Z[zeta_12], with negative exponents allowed.
    z = next(x for x in range(2,prime) if pow(x,12,prime)==1
             and pow(x,6,prime)!=1 and pow(x,4,prime)!=1)
    powers = [pow(z,k,prime) for k in range(12)]
    labels = list(product(range(2),range(3)))
    def phase(a, j, q):
        b,x = labels[a]
        h,y = labels[j]
        return (6*b*h+4*x*y+(3*b+4*x*x if q else 0)) % 12
    keys = [(q,a,j) for q in (0,1) for a in range(1,6) for j in range(6) if q or j]
    basis = rank_engine(prime,len(keys))
    rows, independent = [], []
    def add(g,z0):
        if z0 % prime:
            raise ValueError("not a solution of the triple equations")
        row = [g.get(k,0)%prime for k in keys]
        rows.append(row)
        if basis.insert(basis.pack(row)):
            independent.append(len(rows)-1)

    for q in (0,1):
        for i,j in permutations(range(6),2):
            exponents = [phase(a,j,q)-phase(a,i,q) for a in range(6)]
            exact_zero(exponents)
            terms = [powers[t%12] for t in exponents]
            g={}
            for a,t in enumerate(terms):
                g[q,a,j],g[q,a,i]=t,-t
            add(g,sum(terms))
    for i,j in product(range(6),repeat=2):
        steps = [(phase(a,j,1)-phase(a,i,0))%12 for a in range(6)]
        exact_zero((a-b for a in steps for b in steps),6)
        f = [powers[t] for t in steps]
        b = [powers[-t%12] for t in steps]
        sf,sb = sum(f),sum(b)
        g={}
        for a in range(6):
            term=f[a]*sb-b[a]*sf
            g[1,a,j], g[0,a,i] = term,-term
        add(g,sf*sb-6)
    if len(independent) != len(keys):
        raise ValueError("no full-rank minor")
    det = minor_det([rows[i] for i in independent],prime)
    if not det: raise ValueError("singular selected minor")
    return {"prime":prime,"root":z,"variables":len(keys),"equations":len(rows),
            "rank":len(basis.pivots),"minor_rows":independent,"minor_determinant":det}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine",type=Path,default=Path(__file__).resolve().parents[2]/"code/python")
    sys.path.insert(0,str(parser.parse_args().engine))
    from macaulay import ModularBasis
    for prime in (241,1201):
        print(check(prime,ModularBasis))
