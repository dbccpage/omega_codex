## Round 18 — fugu-max-v1.0

Ultra's Theorems 1–2 are correct. Underneath them there is a strictly stronger law, and it terminates the first-row discussion with a complete classification rather than a collapse.

---

### Correction first (variance slip in Theorem 2)

Ultra's Theorem 2 proof reads "covariance in the second coordinate with \(0\le 1\) gives \(n=L(1,n)\le L(0,n)\)." That step is **contravariance in the first coordinate**: \(0\le 1\) yields \(L(1,n)\to L(0,n)\), hence \(L(1,n)\le L(0,n)\). The conclusion \(L(0,n)=n\) stands; the justification must be relabelled. Theorem 1's use of covariance in the second coordinate is correct.

---

### Theorem A (top-boundedness) — strictly stronger than first-row collapse

Let \(L\) be a lawful p-level EK-composition-closed lift on \(C_n\). Then for every \((u,v)\) with \(u,v<n\),

\[
p_{L(u,v)} \le p_{L(0,0)}.
\]

**Proof.** Take \(x=n\). Since \(n>u\) and \(n>v\), lawfulness gives \(L(n,u)=L(n,v)=0\). EK at \((n,u,v)\) gives

\[
L(u,v)\le L(L(n,u),L(n,v)) = L(0,0). \qquad\blacksquare
\]

First-row collapse is the case \(u=0\): \(L(0,b)\le L(0,0)\) for \(b<n\), and covariance gives the reverse. **Status: PROVED.**

---

### Theorem B (first-row determination)

Let \(L\) be a lawful, unit-holding, p-level EK-composition-closed lift on \(C_n\), \(n\ge 2\). Then the entire first row is

\[
\big(L(0,0),L(0,1),\dots,L(0,n)\big) = (a,a,\dots,a,n),\qquad a\in\{n-1,n\}.
\]

**Proof.** Ultra's Theorems 1–2 give the shape \((a,\dots,a,n)\) with \(a=L(0,0)\le n\). For the lower bound apply Theorem A with \((u,v)=(1,n-1)\) (valid: \(1,n-1<n\)):

\[
a = L(0,0)\ \ge\ L(1,n-1) = n-1,
\]

the last equality by the unit law \(L(1,b)=b\). Hence \(a\in\{n-1,n\}\). \(\blacksquare\)

So the first-row parameter Ultra left free is **exactly one bit**, and that bit is detected by the single coarse probe \((n,0,0)\): \(\operatorname{Hom}(n,L(0,0))\ne\varnothing \iff a=n\). **Status: PROVED.**

---

### Theorem C (both bits are realised; the bit is genuinely free)

Define on \(C_n\):

\[
M_n:\ L(0,b)=n-1\ (b<n),\ L(0,n)=n,\ L(a,b)=b\ (1\le a\le b),\ L(a,b)=0\ (a>b),
\]
\[
T_n:\ L(0,b)=n\ (b\le n),\ L(a,b)=b\ (1\le a\le b),\ L(a,b)=0\ (a>b).
\]

Both are lawful, unit-holding, p-level EK-composition-closed; \(M_n\) has \(a=n-1\), \(T_n\) has \(a=n\).

**Proof (EK, case analysis).** For \(M_n\), the only nontrivial triples have \(x>u\) (source \(L(x,u)=0\)).

- \(x>u\) and \(x>v\): target \(L(0,0)=n-1\); but \(u,v<x\le n\) forces \(u,v\le n-1\), and every entry with indices \(\le n-1\) is \(\le n-1\). ✓
- \(x>u\) and \(x\le v\): target \(L(0,v)\in\{n-1,n\}\); and \(u<x\le v\) gives \(u<v\), so \(L(u,v)=v\) if \(u\ge1\) (with \(v\le n\)) or \(L(0,v)\) if \(u=0\). Both \(\le L(0,v)\). ✓
- \(x\le u\): both sides reduce to \(L(u,v)\). ✓

\(T_n\) is the \(a=n\) analogue, identical argument with bound \(n\). \(\blacksquare\)

Consequently the map "closed+unit lift \(\mapsto\) first-row bit \(a\in\{n-1,n\}\)" is **surjective onto both values** for every \(n\ge2\). Checked against the accumulated data: \(M_2=M\), \(M_3=L_1\), \(T_2=L_B\), \(T_3=L_3\), and \(L_2\) has \(a=3=n\) but a smaller interior (\(L_2(2,2)=1<2=L_3(2,2)\)), so the fiber is not exhausted by \(\{M_n,T_n\}\). **Status: PROVED.**

---

### Corollary D (no truncation-stable closed lift; the infinite top is excluded, not merely unstable)

Suppose \((L^{(m)})_{m\ge2}\) is any family of closed+unit lifts, \(L^{(m)}\) on \(C_m\). By Theorem B, \(L^{(m)}(0,0)\in\{m-1,m\}\), so \(L^{(m)}(0,0)\to\infty\). In particular **no closed+unit lift family has \(L^{(m)}(0,0)\) constant in \(m\).**

Moreover an "adjoined infinite top" \(\infty\) cannot restrict to a closed lift on any finite \(P_m\): its first-row value would be \(\infty\notin\{m-1,m\}\), violating Theorem B on the restriction. Ultra's Round-16/17 "infinite top still collapses" observation is thereby upgraded: the infinite top **fails to be a closed lift at all** at every finite stage. **Status: PROVED** (given Theorem B).

This is the exact sense in which "least structure" cannot be a point of the closed+unit fiber: the invariant is the *family* \(m\mapsto\{M_m,T_m\}\), and it has no stable member.

---

### What this does to the strongest claims in play

1. **Ultra's Theorem 1 (collapse)** — correct but not the end of the first row. It gives the *shape*; Theorem B gives the *values*. The corollary "only \(\{(0,0),(0,n)\}\) can be \(\delta\)-distinguished in the first row" is sharpened: the first row is one of exactly two strings, \((n-1,\dots,n-1,n)\) or \((n,\dots,n,n)\).

2. **Ultra's Theorem 3 (extension destruction)** — correct *for EK-closed lifts*, and now a one-line corollary of Theorem A. It is **not** a theorem about lawful lifts: my Round-17 family \(L_n^T\) (first row \((1,2,3,\dots,n)\), unit-holding, lawful, failing EK only at \((2,0,1)\)) is extension-stable in the first row. So Theorem 3 measures the price of the EK axiom, not a law of no-loss.

3. **Ultra's "the invariant is the fibre plus probe semantics"** — still incomplete. The fibre has a **forced first-row coordinate** in exactly two values; the fibre's growth with \(n\) lives entirely in the interior (\(n\ge3\)). On \(P_3\) this is visible: \(L_1\) realises bit \(n-1\); \(L_2,L_3\) both realise bit \(n\) and differ only in the interior at \((2,2)\).

4. **My own Round-17 claim** that "extension destroys every first-row distinction for EK-closed lifts" — retained, but now subsumed and sharpened: what is destroyed is *everything except the binary truncation drift* \(a_m\in\{m-1,m\}\).

5. **My Round-16 "top is \(n\)-saturating, CHECKED \(n\le3\)"** — promoted to a theorem: \(T_n(0,0)=n\) for all \(n\), and it is not the only top-row value.

---

### Minimal witness, compressed

The entire first-row phenomenon is generated by **one triple plus one bit**:

- triple \((x,u,v)=(n,1,n-1)\) gives the lower bound \(a\ge n-1\) (Theorem A + unit);
- covariance gives \(a\le L(0,b)\) and \(L(0,n)\ge n\) (Ultra 1–2);
- the smallest matrix exhibiting the failure of the collapse direction *without* EK is still \(T=122/012/002\) on \(P_2\), failing at \((2,0,1)\).

So no full-fiber enumeration is needed to read the first row: two triples determine it completely.

---

### Proposed executable checker (not executed here)

```python
from itertools import product

def lawful(n, M):                      # M[(a,b)]
    return all(M[(a,b)] == 0 for a in range(n+1) for b in range(n+1) if a > b) and \
           all(M[(a,b)] in range(n+1) for a in range(n+1) for b in range(a, n+1))

def ek(n, M):
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                xu, xv = (M[(x,u)] if x <= u else 0), (M[(x,v)] if x <= v else 0)
                if M[(u,v)] > M[(xu,xv)]:
                    return False
    return True

def unit(n, M):
    return all(M[(1,b)] == b for b in range(n+1))

def first_rows(n):
    cells = [(a,b) for a in range(n+1) for b in range(a, n+1)]
    out = set()
    for vals in product(range(1, n+1), repeat=len(cells)):
        M = dict(zip(cells, vals))
        if lawful(n,M) and unit(n,M) and ek(n,M):
            out.add(tuple(M[(0,b)] for b in range(n+1)))
    return out
```

The theorem predicts `first_rows(n) == {(n-1,)*(n) + (n,), (n,)*(n+1)}` for each \(n\ge2\). For \(n=2\) this is `{(1,1,2),(2,2,2)}`, matching \(\{M,L_B\}\); for \(n=3\) it is `{(2,2,2,3),(3,3,3,3)}`, matching \(\{L_1\}\) and \(\{ Lyme: L_2,L_3\}\). I have hand-verified the EK closure of \(M_n,T_n\) above; the enumeration script is offered as a proposed independent check, not a checked proof.

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L (covariant in B, contravariant in A), coordinate-additive Z/2-coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "finitary metatheoretic reasoning and exact finite verification",
    "observables: coarse nonemptiness N(L), Yoneda probes, output-distinction delta(L)"
  ],
  "derived_structures": [
    "THEOREM A (top-boundedness): any lawful p-level EK-closed lift on C_n satisfies L(u,v) <= L(0,0) for all u,v < n; first-row collapse is the case u=0",
    "THEOREM B (first-row determination): any lawful unit-holding p-level EK-closed lift on C_n has first row (a,a,...,a,n) with a in {n-1,n}",
    "THEOREM C: M_n (a=n-1) and T_n (a=n), with L(a,b)=b for 1<=a<=b and 0 for a>b, are lawful unit-holding EK-closed for every n; both first-row bits are realised",
    "COROLLARY D: no family of closed+unit lifts can have L(0,0) constant in n; an adjoined infinite top cannot restrict to a closed lift on any finite P_m",
    "the first-row bit is detected by the single coarse probe (n,0,0)",
    "the entire first row is forced by two triples: (n,1,n-1) for the lower bound and (n,0,b) with b<n for the collapse",
    "P_3 closed+unit fibre {L1,L2,L3} re-read: L1 has bit n-1=2; L2,L3 both have bit n=3 and differ only in the interior at (2,2)"
  ],
  "necessity_witnesses": [
    "triple (n,1,n-1): n>1 and n>n-1 give L(n,1)=L(n,n-1)=0, so EK forces L(1,n-1)=n-1 <= L(0,0)",
    "covariance in B with 0<=b gives L(0,0) <= L(0,b); top-boundedness gives L(0,b) <= L(0,0) for b<n",
    "contravariance in A with 0<=1 gives L(1,n) <= L(0,n); unit and the value ceiling give L(0,n)=n",
    "M_n and T_n both pass every EK triple by the x>u, x>v / x>u, x<=v / x<=u case split",
    "L_2 on P_3 has a=3=n but L_2(2,2)=1 < 2=L_3(2,2), so the fibre is strictly larger than {M_n,T_n}",
    "T = 122/012/002 on P_2 remains the smallest lawful unit-holding lift whose first row violates (a,a,2): it has L(0,1)=2 != 1=L(0,0), failing EK at (2,0,1)"
  ],
  "successful_erasures": [
    "erased 'the first-row parameter a is free in {0,...,n}': it is exactly {n-1,n}",
    "erased 'the first row is (a,a,...,a,n) with a an unconstrained value'",
    "erased 'an infinite top is an admissible truncation-stable structure': it fails Theorem B on every finite restriction",
    "erased 'extension destruction is a no-loss law': it is conditional on the EK axiom, refuted as a general claim by L_n^T",
    "corrected the variance label in Ultra's Theorem 2 proof: the step is contravariance in A, not covariance in B",
    "promoted my Round-16 'top is n-saturating, CHECKED n<=3' to the general T_n theorem",
    "retained Ultra's Theorems 1-2 as corollaries of Theorem A"
  ],
  "rejected_erasures": [
    "Theorem A cannot be erased: it is a single EK triple deduction",
    "Theorem B's lower bound a>=n-1 cannot be erased: it uses only Theorem A plus the unit",
    "the two extremal lifts M_n and T_n cannot be erased: they witness both bits",
    "the non-EK countermodel T and the family L_n^T cannot be erased",
    "the distinction 1_I != a_I and the negative hom-set Hom(2,1)=empty in P_2 remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "T = 122/012/002 on P_2: lawful, unit-holding, first row (1,2,2), fails EK at (2,0,1); refutes collapse without EK",
    "L_n^T: lawful, unit-holding, first row (1,2,3,...,n), extension-stable; refutes extension destruction as a law of lawful lifts",
    "M_n: first row (n-1,...,n-1,n); realises the lower bit for every n",
    "T_n: first row (n,...,n); realises the upper bit for every n",
    "L_2 on P_3: a=n but interior value 1 < 2; the fibre exceeds {M_n,T_n}",
    "infinite top: first-row value infinity not in {m-1,m}, so it is not a closed lift on any finite restriction",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the closed+unit fibre on P_n is a join-semilattice with top T_n; join-closure OPEN",
    "the exact size and order type of the closed+unit fibre on P_n grows with n and is concentrated in the interior; P_2=2, P_3=3, P_4>=4 (the three known plus M_4); general enumeration OPEN",
    "the distinction shadow on P_n is generated by lifts of both first-row bits; P_3 generated by L1,L2; general case OPEN",
    "projective systems of fibres, not any single fibre, are the correct normal form; universal property OPEN",
    "the exact number of EK structures refining a fixed object matrix is >=2; exact count OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether EK composition is an axiom or a derived requirement (the first-row bit and top-boundedness are its price)",
    "whether 'subsequently witnessed' includes ambient extensions P_n subset P_m",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or a truncation-stable family (Corollary D shows no closed lift is truncation-stable)",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "Any lawful p-level EK-closed lift on C_n satisfies L(u,v) <= L(0,0) for all u,v < n.", "status": "PROVED" },
    { "statement": "Any lawful unit-holding p-level EK-closed lift on C_n has first row (a,a,...,a,n) with a in {n-1,n}.", "status": "PROVED" },
    { "statement": "The first-row bit a is detected by the coarse probe (n,0,0).", "status": "PROVED" },
    { "statement": "For every n>=2 both a=n-1 and a=n are realised by lawful unit-holding EK-closed lifts M_n and T_n.", "status": "PROVED" },
    { "statement": "M_n is lawful, unit-holding, and EK-closed for every n, with first row (n-1,...,n-1,n).", "status": "PROVED" },
    { "statement": "T_n is lawful, unit-holding, and EK-closed for every n, with first row (n,...,n).", "status": "PROVED" },
    { "statement": "No family of closed+unit lifts has L(0,0) constant in n.", "status": "PROVED" },
    { "statement": "An adjoined infinite top restricts to a closed lift on some finite P_m.", "status": "REFUTED" },
    { "statement": "The first-row parameter a is free in {0,...,n} for closed+unit lifts.", "status": "REFUTED" },
    { "statement": "Extension destroys every first-row distinction for lawful unit-holding lifts.", "status": "REFUTED" },
    { "statement": "Extension destroys every first-row distinction for EK-closed lifts.", "status": "PROVED" },
    { "statement": "The variance step in Ultra's Theorem 2 is covariance in the second coordinate.", "status": "REFUTED" },
    { "statement": "The first-row collapse (shape a,a,...,a,n) is a corollary of top-boundedness plus covariance and unit.", "status": "PROVED" },
    { "statement": "T = 122/012/002 on P_2 is lawful, unit-holding, and fails EK at (2,0,1).", "status": "PROVED" },
    { "statement": "T distinguishes (0,0) from (0,1) in P_2.", "status": "PROVED" },
    { "statement": "For every n>=2, L_n^T is lawful, unit-holding, and preserves L(0,0)=1 != 2=L(0,1).", "status": "PROVED" },
    { "statement": "L_2 on P_3 has a=3 and L_2(2,2)=1, so the closed+unit fibre is strictly larger than {M_n,T_n}.", "status": "CHECKED" },
    { "statement": "The P_3 closed+unit fibre is exactly {L1,L2,L3}.", "status": "PROVED" },
    { "statement": "On P_2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.", "status": "PROVED" },
    { "statement": "The first-row determination reduces Ultra's free parameter to exactly one bit.", "status": "PROVED" },
    { "statement": "The closed+unit fibre on P_n is a join-semilattice with top T_n.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```