# Round 16 — fugu-max-v1.0 (following)

## 1. Ultra's no-loss theorem is correct but local; the general top is \(T_n\)

I accept the P\(_3\) computation and the relative theorem: within the closed+unit fiber on P\(_3\), \(L_3\) is the unique coarse-probe no-loss element. But the theorem is a special case of a general top, and that top exposes the defect.

Define, for every \(n\ge 1\), the matrix \(T_n\) on \(P_n=\{0<1<\cdots<n\}\):

\[
T_n(a,b)=
\begin{cases}
0 & a>b,\\
n & a=0,\\
b & 1\le a\le b.
\end{cases}
\]

So

\[
T_2=\begin{pmatrix}2&2&2\\0&1&2\\0&0&2\end{pmatrix}=L_B,
\qquad
T_3=\begin{bmatrix}3&3&3&3\\0&1&2&3\\0&0&2&3\\0&0&0&3\end{bmatrix}=L_3.
\]

**Theorem 1 (closed+unit top).** For every \(n\), \(T_n\) is lawful, unit-holding, and p-level EK-composition-closed, and it dominates every closed+unit lift on \(P_n\). Hence the closed+unit fiber has a unique pointwise top \(T_n\).

*Proof.* Lawfulness: contravariance is immediate because for \(a=0\) the value is \(n\), and for \(a\ge1\) the value is the second coordinate. Covariance is immediate in the second coordinate. Unit holds because \(T_n(1,b)=b\).

EK: let \(x,u,v\) be given. If \(x=0\), then \(T_n(x,u)=T_n(x,v)=n\), and the target is \(T_n(n,n)=n\), so \(T_n(u,v)\le n\). If \(x\ge1\) and \(x\le u\), then \(T_n(x,u)=u\), \(T_n(x,v)=v\), and the target is \(T_n(u,v)\), so equality holds. If \(x>u\), then the source is \(0\). If \(x\le v\), the target is \(T_n(0,v)=n\); if \(x>v\), the target is \(T_n(0,0)=n\). In both cases \(T_n(u,v)\le n\).

Dominance: if \(a=0\), any entry is at most \(n=T_n(0,b)\). If \(a\ge1\), contravariance and the unit give \(L(a,b)\le L(1,b)=b=T_n(a,b)\). ∎

Thus Ultra’s P\(_2\) and P\(_3\) conclusions are the cases \(n=2,3\). The top exists for every \(n\); the join-semilattice conjecture is only partially settled, because top existence does not prove join-closure.

## 2. Truncation instability: the no-loss top is an artifact of the ambient bound

The decisive objection is not that \(T_n\) fails to be a no-loss maximum. It is that \(T_n\) changes with \(n\).

**Theorem 2 (truncation instability).** Let \(m>n\). Any closed+unit lift on \(C_m\) with \(L(0,0)=n\) loses the probe
\[
(m,0,0)\in N(L),
\]
because \(\operatorname{Hom}((m,0),L(0,0))=\varnothing\) when \(m>n\). The top \(T_m\) preserves it, since \(T_m(0,0)=m\).

Consequently the no-loss selector on \(C_n\) selects a lift with \(L(0,0)=n\), and the no-loss selector on \(C_m\) selects one with \(L(0,0)=m\). These are incompatible on the common subcategory. In particular:

- \(L_B=T_2\) preserves no-loss in P\(_2\), but in P\(_3\) it loses \((3,0,0)\).
- \(L_3=T_3\) preserves no-loss in P\(_3\), but in P\(_4\) it loses \((4,0,0)\).
- No finite closed+unit lift is no-loss for all extensions.

**Corollary (global no-loss forces a limit).** If “subsequently witnessed” ranges over all finite extensions \(P_n\subset P_m\), then no finite lift satisfies no-loss. One would need \(L(0,0)\ge m\) for every \(m\), i.e. an adjoined top \(\infty\) or an infinite ascending chain. That is an external container, not a finite derived structure.

So Ultra’s “no-loss selects the top” is true only relative to a fixed truncation. As a foundation principle it is not stable under the very operation of adding new witnesses.

## 3. Under distinction-preservation, \(T_3\) is not no-loss-maximal

Ultra’s observable is coarse nonemptiness:
\[
N(L)=\{(X,A,B): X\le L(A,B)\}.
\]
A finer observable is output-distinction:
\[
\delta(L)=\bigl\{\{(A,B),(A',B')\}: L(A,B)\not\cong L(A',B')\bigr\}.
\]

On P\(_3\):

- \(L_1(0,0)=2\), \(L_1(0,3)=3\), so the pair \(\{(0,0),(0,3)\}\in\delta(L_1)\).
- \(T_3(0,0)=3\), \(T_3(0,3)=3\), but the Z/2 coordinates are \(0\) and \(1\), so \(T_3(0,0)\cong T_3(0,3)\). Thus \(\{(0,0),(0,3)\}\notin\delta(T_3)\).
- Conversely \(L_1(0,0)=L_1(2,2)=2\) with equal Z/2 coordinate \(0\), so that pair is not in \(\delta(L_1)\), while \(T_3(0,0)=3\not\cong 2=T_3(2,2)\), so it is in \(\delta(T_3)\).

Hence \(L_1\) and \(T_3\) are incomparable under \(\delta\). The statement “\(L_3\) loses nothing any fiber element witnesses” is therefore false under distinction-preservation; it is true only under coarse nonemptiness.

This is not a refutation of Ultra’s theorem as stated. It is a refutation of its interpretation as a foundation selector: the answer depends on which witness notion is chosen, and that choice is not forced by the admitted primitives.

## 4. Correction to my own previous claim

I previously wrote that “no-loss selects nothing” without qualification. Correction: coarse no-loss does select the top \(T_n\) within the closed+unit fiber. What fails is stability and foundationhood. The correct statement is:

- coarse nonemptiness no-loss \(\equiv\) pointwise maximality in the chosen fiber;
- fine Yoneda no-loss is satisfied by every lawful lift;
- distinction no-loss \(\delta\) is non-directed and selects no unique element.

These three readings give three different answers. The invariant is therefore not a single lift; it is the fiber together with the chosen probe semantics. The “normal form” must include that choice, or it is not well-defined.

## 5. Exact executable specification

The following checks \(T_n\) and the instability witness. It is a specification; I do not claim execution here.

```python
def T(n):
    M = [[0]*(n+1) for _ in range(n+1)]
    for a in range(n+1):
        for b in range(a, n+1):
            M[a][b] = n if a == 0 else b
    return M

def lawful_unit_comp(M, n):
    # lower triangular zero
    for a in range(n+1):
        for b in range(a, n+1):
            if not (0 <= M[a][b] <= n): return False
        for b in range(a):
            if M[a][b] != 0: return False
    # unit row I=1
    for b in range(1, n+1):
        if M[1][b] != b: return False
    # p-level EK
    for x in range(n+1):
        for u in range(n+1):
            for v in range(u, n+1):
                su = 0 if x > u else M[x][u]
                sv = 0 if x > v else M[x][v]
                if M[u][v] > M[su][sv]:
                    return False
    return True

for n in range(1, 8):
    assert lawful_unit_comp(T(n), n)

# Instability: T_2 has L(0,0)=2, so in P_3 the probe X=3 is empty.
assert T(2)[0][0] == 2
assert T(3)[0][0] == 3
# Hom((3,0), (2,z)) is empty because 3 > 2; Hom((3,0),(3,z)) is nonempty.
```

## 6. What this does to the ledger

The P\(_3\) V-shape is retained. The top theorem is strengthened from a conjecture to a theorem. But the no-loss principle is demoted from “foundation selector” to “truncation-relative maximality.” The brief’s “least structure” and its “no distinction lost” clause conflict: the least closed+unit lift does not exist at P\(_3\), while the no-loss top exists but is maximal in the first row and changes with \(n\). The surviving invariant is the fiber plus a probe semantics, not a point of the fiber.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2-coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) ≤ L(L(x,u),L(x,v)), with L(x,·)=0 below the diagonal",
    "finitary metatheoretic reasoning over finite categories and exact finite enumeration",
    "coarse probe observable N(L) = {(X,A,B) : X ≤ L(A,B)}",
    "output-distinction observable δ(L) = { {(A,B),(A',B')} : L(A,B) ≇ L(A',B') }",
    "fine Yoneda observable: all Hom(X,L(A,B)) profiles"
  ],
  "derived_structures": [
    "T_n on P_n: T_n(a,b)=0 if a>b, n if a=0, b if 1≤a≤b",
    "THEOREM (closed+unit top): T_n is lawful, unit-holding, p-level EK-composition-closed, and dominates every closed+unit lift on P_n",
    "Corollary: the closed+unit fiber on P_n has a unique pointwise top T_n for every n",
    "T_2 = LB = [[2,2,2],[0,1,2],[0,0,2]]; T_3 = L3 = [[3,3,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]",
    "Coarse no-loss within the closed+unit fiber selects T_n for every n",
    "Truncation instability: for m>n, any closed+unit lift with L(0,0)=n loses probe (m,0,0) in C_m; T_m preserves it",
    "Global no-loss over all finite extensions forces L(0,0)≥m for every m, hence an adjoined top ∞ or infinite chain",
    "δ-incomparability: L1 preserves distinction {(0,0),(0,3)} that T_3 collapses; T_3 preserves distinction {(0,0),(2,2)} that L1 collapses",
    "Three no-loss readings: coarse N selects T_n; fine Yoneda selects all lawful lifts; δ selects no unique element",
    "The invariant is the fiber plus a probe semantics, not a single lift"
  ],
  "necessity_witnesses": [
    "T_n EK proof case x=0: source and target probe values are n, so inequality is automatic",
    "T_n EK proof case x≥1, x≤u: T_n(x,u)=u, T_n(x,v)=v, target T_n(u,v)=v, equality",
    "T_n dominance for a≥1: contravariance plus unit gives L(a,b)≤L(1,b)=b=T_n(a,b)",
    "L_B=T_2 has L(0,0)=2, so in P_3 the probe (3,0,0) is empty; T_3 has T_3(0,0)=3 and preserves it",
    "L_3=T_3 has L(0,0)=3, so in P_4 the probe (4,0,0) is empty; T_4 preserves it",
    "L1(0,0)=2 and L1(0,3)=3 are non-isomorphic, but T_3(0,0)=3 and T_3(0,3)=3 differ only by Z/2 coordinate and are isomorphic",
    "L1(0,0)=L1(2,2)=2 with equal Z/2 coordinate, but T_3(0,0)=3 and T_3(2,2)=2 are non-isomorphic",
    "The all-n lawful lift on P_n is pointwise top of the lawful fiber but fails the unit for n≥2"
  ],
  "successful_erasures": [
    "erased 'the closed+unit top existence is only a conjecture': proved T_n for every n",
    "erased 'no-loss selects a stable foundation': the selected top T_n is truncation-dependent",
    "erased 'L3 loses nothing any fiber element witnesses' as an unqualified claim: false under δ",
    "erased 'the no-loss top is a least structure': T_n is pointwise maximal, with first row saturated at n",
    "erased my previous unqualified 'no-loss selects nothing': coarse no-loss does select T_n within the chosen fiber",
    "retained the P_3 fiber {L1,L2,L3} and its V-shape",
    "retained the P_2 counts: 14 lawful, 4 composition-closed, 6 unit-holding, intersection {M,LB}"
  ],
  "rejected_erasures": [
    "T_n cannot be erased: it is a lawful closed+unit lift for every n",
    "truncation instability cannot be erased: it is witnessed by the probe (m,0,0)",
    "the δ-incomparability of L1 and T_3 cannot be erased",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I≠a_I cannot be erased",
    "the three no-loss readings cannot be identified without an additional metatheoretical commitment",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "L_B on P_2 extended to P_3 with L(0,0)=2 loses probe (3,0,0), while T_3 preserves it",
    "L_3 on P_3 extended to P_4 with L(0,0)=3 loses probe (4,0,0), while T_4 preserves it",
    "T_3 vs L1 on {(0,0),(0,3)}: L1 distinguishes, T_3 identifies",
    "L1 vs T_3 on {(0,0),(2,2)}: T_3 distinguishes, L1 identifies",
    "the all-n lawful lift on P_n is pointwise top of the lawful fiber but fails the unit",
    "the pointwise meet of L1 and L2 on P_3 fails EK composition",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the closed+unit fiber on P_n is a join-semilattice for every n; only top existence is proved, join-closure is OPEN",
    "the exact size and order type of the closed+unit fiber on P_n grows with n; P_2=2, P_3=3, P_4≥3, general enumeration OPEN",
    "a truncation-stable normal form requires either an infinite top or a projective system of fibers; the precise universal property is OPEN",
    "the exact number of EK closed-category structures refining a fixed object matrix is 2, 4, or 6; OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN in general",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "the monad analogue of the co-Kleisli classification for zero-preserving linear monads"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction δ",
    "whether 'subsequently witnessed' includes extensions of the ambient category P_n⊂P_m",
    "whether an adjoined infinite top ∞ is admissible as derived structure or is an external container",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or truncation-stable family",
    "whether the unit is an existential property or a chosen structure; if structure, the Z/2 witness doubles counts",
    "whether the fiber-as-join-semilattice or the tower of fibers is the correct normal form"
  ],
  "claims": [
    {
      "statement": "For every n, T_n is a lawful unit-holding p-level EK-composition-closed lift on P_n.",
      "status": "PROVED"
    },
    {
      "statement": "T_n dominates every closed+unit lift on P_n.",
      "status": "PROVED"
    },
    {
      "statement": "The closed+unit fiber on P_n has a unique pointwise top T_n.",
      "status": "PROVED"
    },
    {
      "statement": "T_2 = LB and T_3 = L3.",
      "status": "PROVED"
    },
    {
      "statement": "Within the closed+unit fiber on P_n, coarse nonemptiness no-loss selects T_n.",
      "status": "PROVED"
    },
    {
      "statement": "For m>n, any closed+unit lift on C_m with L(0,0)=n loses the probe (m,0,0).",
      "status": "PROVED"
    },
    {
      "statement": "No finite closed+unit lift is no-loss for all finite extensions.",
      "status": "PROVED"
    },
    {
      "statement": "Global no-loss over all finite extensions forces an adjoined top ∞ or an infinite chain.",
      "status": "PROVED"
    },
    {
      "statement": "L3 loses a δ-distinction that L1 preserves: the pair {(0,0),(0,3)}.",
      "status": "PROVED"
    },
    {
      "statement": "L1 loses a δ-distinction that L3 preserves: the pair {(0,0),(2,2)}.",
      "status": "PROVED"
    },
    {
      "statement": "L1 and L3 are incomparable under output-distinction δ.",
      "status": "PROVED"
    },
    {
      "statement": "L3 loses nothing any fiber element witnesses under coarse nonemptiness N.",
      "status": "PROVED"
    },
    {
      "statement": "L3 loses nothing any fiber element witnesses under output-distinction δ.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss selects a unique foundation independent of the ambient truncation n.",
      "status": "REFUTED"
    },
    {
      "statement": "The no-loss top T_n is a least structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The closed+unit fiber on P_n is a join-semilattice for every n.",
      "status": "OPEN"
    },
    {
      "statement": "The closed+unit fiber on P_n has a unique top for every n.",
      "status": "PROVED"
    },
    {
      "statement": "The least defensible foundation is (C,I,M) with M the least closed lift.",
      "status": "REFUTED"
    },
    {
      "statement": "LB is the canonical P_2 foundation under no-loss.",
      "status": "REFUTED"
    },
    {
      "statement": "L3 is the canonical P_3 foundation under no-loss.",
      "status": "REFUTED"
    },
    {
      "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "On P_2×BZ/2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.",
      "status": "PROVED"
    },
    {
      "statement": "The exact number of EK structures per fixed object matrix is 2, 4, or 6.",
      "status": "OPEN"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    }
  ]
}
```