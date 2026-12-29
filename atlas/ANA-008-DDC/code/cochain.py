"""F2 cochain segment + diagnostics; integer triangle closure; MC deformation.
Exact int/Fraction only. gamma := Hamming weight of d1(residual) is this
package's definition (Rust delegated gamma2 outside the reviewed directory)."""
from fractions import Fraction
from itertools import combinations

class CochainError(ValueError): pass

class BinaryLinearMap:
    def __init__(self, rows, domain_dim):
        rows = tuple(tuple(int(b) for b in r) for r in rows)
        if any(len(r) != domain_dim for r in rows): raise CochainError("ragged rows")
        if any(b not in (0,1) for r in rows for b in r): raise CochainError("non-binary entry")
        self.rows, self.domain_dim, self.codomain_dim = rows, domain_dim, len(rows)
    def apply(self, v):
        if len(v) != self.domain_dim: raise CochainError("dimension mismatch")
        return tuple(sum(a*b for a,b in zip(r,v)) % 2 for r in self.rows)
    def image(self):
        return {self.apply(tuple((n>>i)&1 for i in range(self.domain_dim)))
                for n in range(1 << self.domain_dim)}
    def __eq__(self, o): return isinstance(o, BinaryLinearMap) and (self.rows,self.domain_dim)==(o.rows,o.domain_dim)
    def __hash__(self): return hash((self.rows,self.domain_dim))

class BinaryCochainSegment:
    """C^{k-1} --prev--> C^k --next--> C^{k+1}, next∘prev = 0 on basis."""
    def __init__(self, degree, prev, next_):
        if prev.codomain_dim != next_.domain_dim: raise CochainError("prev.codomain != next.domain")
        for i in range(prev.domain_dim):
            e = tuple(1 if j==i else 0 for j in range(prev.domain_dim))
            if any(next_.apply(prev.apply(e))):
                raise CochainError(f"d1∘d0 != 0 on basis {i}")
        self.degree, self.prev, self.next = degree, prev, next_
        self.residual_dim = prev.codomain_dim
    def diagnose(self, residual):
        if len(residual) != self.residual_dim: raise CochainError("residual dimension")
        phi = min(sum(a!=b for a,b in zip(residual,img)) for img in self.prev.image())
        gamma = sum(self.next.apply(residual))
        cls = "Exact" if phi==0 else "StabilizedSurvivor" if gamma==0 else "Open"
        return {"phi":phi,"gamma":gamma,"class":cls}
    def __eq__(self,o): return isinstance(o,BinaryCochainSegment) and (self.degree,self.prev,self.next)==(o.degree,o.prev,o.next)
    def __hash__(self): return hash((self.degree,self.prev,self.next))

def simplex_segment(d):
    """Vertices d+2; prev = incidence d-subsets->(d+1)-subsets; next = parity row."""
    if not 1 <= d <= 10: raise CochainError("degree out of supported range")
    verts = range(d+2); small=list(combinations(verts,d)); big=list(combinations(verts,d+1))
    prev = BinaryLinearMap([tuple(1 if set(s)<=set(b) else 0 for s in small) for b in big], len(small))
    nxt = BinaryLinearMap([tuple(1 for _ in big)], len(big))
    return BinaryCochainSegment(d, prev, nxt)

def triangle_closure(c, a, b, cc):
    """c: dict (u,v)->int, canonically oriented storage, sign flip on reverse."""
    def get(u,v):
        if (u,v) in c: return c[(u,v)]
        if (v,u) in c: return -c[(v,u)]
        return 0
    return get(a,b)+get(b,cc)+get(cc,a)
def gamma2_face(c,a,b,cc): return abs(triangle_closure(c,a,b,cc))

def _matmul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def maurer_cartan_obstruction(d_i, d_next, mu_i, mu_next):
    """O(mu) = d^{i+1} mu^i + mu^{i+1} d^i + mu^{i+1} mu^i, exact entries."""
    terms=[_matmul(d_next,mu_i),_matmul(mu_next,d_i),_matmul(mu_next,mu_i)]
    return [[sum(t[i][j] for t in terms) for j in range(len(terms[0][0]))] for i in range(len(terms[0]))]
def deformation_admissible(d_i,d_next,mu_i,mu_next):
    return all(x==0 for row in maurer_cartan_obstruction(d_i,d_next,mu_i,mu_next) for x in row)
