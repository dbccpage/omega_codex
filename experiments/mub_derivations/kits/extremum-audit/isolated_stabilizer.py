"""Test the 432 listed projective actions on Erlwein's exact isolated witness."""
import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

def run(source):
    sys.path.insert(0, str(source))
    import numpy as np
    from mub6_d6_wall_attainment_exact import L1, W0, W1, W2, coefficient_gram
    from mub6_gw_exact_group import build_exact_group
    group = build_exact_group()
    w = [W0,W1,W2]
    zero = L1.rat(0)
    lam = coefficient_gram()
    rg = range(6)
    rho = [[sum((lam[l][k]*L1(w[k][i]*w[l][j].conj()) for k,l in
                product(range(3),repeat=2)),zero) for j in rg] for i in rg]
    rc = [[v.conj() for v in row] for row in rho]
    p=241
    t=next(x for x in range(2,p) if (x**8-x**4+1)%p==0)
    s=next(x for x in range(p) if (x*x-5)%p==0)
    @lru_cache(maxsize=None)
    def evaluate(a):
        return sum(v.numerator*pow(v.denominator,-1,p)*pow(t,i,p) for i,v in enumerate(a))%p
    def ev(m):
        return np.array([[evaluate(tuple(v.p.a))+s*evaluate(tuple(v.q.a)) for v in row] for row in m],dtype=np.int64)%p
    target=ev(rho)
    keys=set()
    fixed=[]
    for kind,src in (("unitaries",rho),("antis",rc)):
        count=0
        srcmod=ev(src)
        for m in group[kind]:
            mat=np.array([[evaluate(tuple(v.a)) for v in row] for row in m],dtype=np.int64)
            star=np.array([[evaluate(tuple(v.conj().a)) for v in row] for row in m],dtype=np.int64).T
            image=(mat@srcmod%p)@star%p
            keys.add(image.tobytes())
            if not np.array_equal(image,target):
                continue
            # A reduction may collide. Check every candidate stabilizer in characteristic zero.
            for i,j in product(rg,repeat=2):
                left=sum((src[k][j]*L1(m[i][k]) for k in rg),zero)
                right=sum((rho[i][k]*L1(m[k][j]) for k in rg),zero)
                if left != right:
                    raise ValueError("finite-field stabilizer failed the characteristic-zero check")
            count+=1
        fixed.append(count)
    if (len(group["unitaries"]),len(group["antis"]),len(keys),fixed)!=(216,216,72,[3,3]):
        raise ValueError("isolated orbit data differ")
    return {"group_order":432,"reduced_distinct_images":len(keys),
            "exact_unitary_stabilizers":fixed[0],"exact_antiunitary_stabilizers":fixed[1],
            "orbit_size":432//sum(fixed)}

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=Path(__file__).resolve().parents[1]/"isolated-wall/python")
    print(run(parser.parse_args().source.resolve()))
