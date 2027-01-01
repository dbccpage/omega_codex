**RW-001 RESPONSE — AuthorityEffect: None**

## 1. Strongest derived result

Let the directed comparison record be \(c(A,B)=c(B,C)=c(C,A)=1\), with reversal \(c(x,y)=-c(y,x)\) and path addition \(c(x,y)+c(y,z)\leadsto c(x,z)\).

Then over \(\mathbb Q\):

\[
c(A,B)+c(B,C)+c(C,A)=1+1+1=3\neq 0.
\]

If \(c(x,y)=s(y)-s(x)\) for a single-valued rational potential \(s\), then telescoping gives

\[
c(A,B)+c(B,C)+c(C,A)
=(s_B-s_A)+(s_C-s_B)+(s_A-s_C)=0.
\]

Hence the three records admit no rational potential representation.  
**Status: PROVED / CHECKED.**

The nonzero value \(3\) is the first derived obstruction. Under reversal of the loop it changes sign; under a rational rescaling of all records it scales linearly. Nonvanishing is invariant under nondegenerate rescaling.

---

## 2. Task 1 — Exact inventory

| Layer | Content | Status |
|---|---|---|
| Witnessed/initial | Three distinguishable marks \(A,B,C\); directed records \(AB=1,BC=1,CA=1\) | Given record; **ASSUMED as presented** |
| Supplied algebraic terms | Reversal changes sign; consecutive comparisons add | **ASSUMED supplied** |
| Derived algebraic facts | \(BA=CB=AC=-1\); \(c(A,B)+c(B,C)=c(A,C)=2\) formally along that path; direct record gives \(c(A,C)=-c(C,A)=-1\); discrepancy \(3\) | **PROVED** |
| Derived invariant | Loop sum \(L=c(A,B)+c(B,C)+c(C,A)=3\) | **PROVED / CHECKED** |
| Derived obstruction | No \(s:A,B,C\to\mathbb Q\) satisfies \(c(x,y)=s(y)-s(x)\) | **PROVED** |
| Not derived | Distance, angle, area, dimension, surface, embedding, physical field, geometric curvature | **UNRESOLVED / NOT IMPLIED** |

The records do not identify the number \(1\) with a length, angle, time step, or physical unit. They are directed rational comparison values only.

---

## 3. Task 2 — Obstruction and exact certificate

Suppose \(a=s_A,b=s_B,c=s_C\in\mathbb Q\). The equations are

\[
b-a=1,\qquad c-b=1,\qquad a-c=1.
\]

Adding them gives \(0=3\), impossible in \(\mathbb Q\). Equivalently, the first two imply \(c-a=2\), while the third requires \(a-c=1\), i.e. \(-2=1\).

### Invariance

- Translating all potentials \(s_x\mapsto s_x+t\) changes no difference.
- If two potentials existed for the same connected three-mark incidence, their difference would be constant, so the residual would be unchanged.
- Adding any exact comparison \(s(y)-s(x)\) to a comparison cochain does not change the loop sum.
- The residual changes sign under loop-orientation reversal and scales with a change of comparison unit.
- Enlarging the codomain, e.g. to \(\mathbb R/3\mathbb Z\), is **not** a change of potential; it is a structural lift to a quotient codomain. It is treated separately below.

### Finite certificate

```python
from fractions import Fraction as F

edges = {('A','B'): F(1), ('B','C'): F(1), ('C','A'): F(1)}
loop  = [('A','B'), ('B','C'), ('C','A')]

holonomy = sum((edges[e] for e in loop), F(0))
assert holonomy == F(3)

# Normalize s_A = 0. The first two records force:
sA = F(0)
sB = sA + edges[('A','B')]      # 1
sC = sB + edges[('B','C')]      # 2
predicted_CA = sA - sC          # -2
residual = edges[('C','A')] - predicted_CA
assert residual == F(3)

# Direct contradiction certificate: sum of equation coefficients is zero,
# but sum of right-hand sides is 3.
assert (F(-1)+F(1)+F(0)) + (F(0)+F(-1)+F(1)) + (F(1)+F(0)+F(-1)) == 0
assert F(1)+F(1)+F(1) == 3

print("holonomy =", holonomy, "residual =", residual)
```

**Status: CHECKED.** This is an exact finite rational certificate.

---

## 4. Task 3 — Insufficiency for geometric curvature

The obstruction is **not sufficient** to establish geometric curvature. Three completions preserve the original records but interpret the obstruction differently.

### Completion M1 — Pure incidence/algebraic holonomy

Keep only the three marks, directed edges, and additive comparison values. Add no faces or geometric objects. The result is “no single-valued rational potential exists”; curvature is undefined because no face, connection, metric, or carrier exists.

### Completion M2 — Quotient-codomain/winding completion

Interpret comparisons in the additive quotient \(\mathbb R/3\mathbb Z\), with

\[
s_A=[0],\quad s_B=[1],\quad s_C=[2].
\]

Then

\[
s_B-s_A=[1],\quad s_C-s_B=[1],\quad s_A-s_C=[1]
\]

in the quotient. The rational loop sum \(3\) maps to zero modulo \(3\). This supports a winding/holonomy interpretation, not curvature. It explicitly introduces a quotient codomain.

### Completion M3 — Filled-face defect completion

Attach one formal two-face \(f\) with boundary

\[
\partial f=A{\to}B+B{\to}C+C{\to}A
\]

and assign the face the algebraic evaluation

\[
K(f)=c(A,B)+c(B,C)+c(C,A)=3.
\]

This permits a combinatorial curvature/defect interpretation on that face. It still introduces no geometric metric, surface, embedding, or geometric curvature. Calling \(K(f)\) “geometric curvature” would be an unlicensed identification.

**Conclusion:** the same \(3\) can be algebraic nonexactness, quotient winding, or an assigned combinatorial face defect. Therefore nonzero loop obstruction alone does not entail geometric curvature.  
**Status of insufficiency: PROVED by distinguishable completions; geometric curvature itself remains UNRESOLVED.**

---

## 5. Task 4 — Necessary distinctions by demand

| Demand | Required addition | Unnecessary data |
|---|---|---|
| Certify no rational potential | None; already complete | Faces, transport, metric |
| Distinguish unfilled cycle from filled boundary | Boundary/filling relation or formal two-cell incidence | Metric, angle, physical units |
| Define local combinatorial curvature/defect | Face-level boundary evaluation \(K(f)=\sum_{\partial f}c\), with oriented incidence | Ambient embedding |
| Distinguish curvature from global winding | Both face filling and comparison of local face evaluations/path transport; local contractibility or equivalent constraint | Physical interpretation |
| Define geometric curvature | Geometric connection/metric coherence and a declared geometric carrier | Not licensed here |
| Length/angle geometry | Length or angle data | Necessary only if those notions are demanded, not now |

Additional edge records alone do not generally remove the loop invariant: subdivision with additive values preserves total loop sum. Metric data would import far more than the present demand and is rejected at this stage.

The next genuinely necessary distinction is:

> **Is the three-edge loop merely an unfilled cycle carrying holonomy, or is it the boundary of a declared local face whose boundary evaluation is recorded as defect?**

That is not available from the existing records.

---

## 6. Task 5.1–5.4 — Candidate lift menu

No lift is executed below. Each is a proposal only.

### Lift L1 — Formal boundary-filling relation

1. **Obstruction:** Nonzero loop sum cannot distinguish global holonomy/winding from a local face defect because no face or boundary relation is recorded.
2. **Additional structure:** One formal two-cell \(f\) with oriented incidence \(\partial f=(A,B)+(B,C)+(C,A)\), and a two-record evaluation \(K(f)=\sum_{\partial f}c\).
3. **Retained distinctions:** Marks \(A,B,C\), directed edge values, reversal, addition, the rational value \(3\), and the distinction between unfilled cycle and filled face.
4. **Verification obligation:** Recompute \(K(f)=3\); verify orientation reversal gives \(-3\); verify no identification \(K(f)=\) geometric curvature has been made; verify both filled and unfilled completions remain representable.
5. **Mathematical cost:** One two-cell plus a signed boundary relation; finite and local.
6. **External assumptions introduced:** Associativity/linearity of formal boundary incidence and oriented addition. No geometric, metric, physical, or ambient assumptions.

### Lift L2 — Explicit path-groupoid/transport closure

1. **Obstruction:** Only consecutive addition is supplied; behavior over concatenated paths, identities, and reversal is not explicitly recorded as a global composition structure.
2. **Additional structure:** Formal path category generated by the three edges, with reversal as inverse, identity loops, and additive path transport.
3. **Retained distinctions:** All initial records and the residual \(3\); preserves direct path versus alternative path discrepancy.
4. **Verification obligation:** Verify associativity and identities; verify reversal gives inverse transport; compute transport around the loop as \(3\); verify that this alone still does not distinguish curvature from winding.
5. **Mathematical cost:** Closure under finite path concatenation; modest symbolic growth.
6. **External assumptions introduced:** Associativity, identity, and additive-group structure for comparison values.

### Lift L3 — Refined/additional comparison records

1. **Obstruction:** The three coarse edge records do not localize where an inconsistency sits or whether subdivision would expose a defect.
2. **Additional structure:** Insert additional marked subdivision points or parallel comparison records, with additive refinement rules.
3. **Retained distinctions:** Original three records, reversal, loop value, and marked identities.
4. **Verification obligation:** Show that additive subdivision preserves total loop evaluation \(3\); verify whether any proposed extra record contradicts or merely redistributes the residual; retain any new record as additional data rather than overwriting old records.
5. **Mathematical cost:** Additional vertices/edges and consistency checks.
6. **External assumptions introduced:** A subdivision/addition convention and comparability of refined segments.

**Rejected for now:** metric, angle, embedding, or length-data lift. It is not necessary for the immediate distinction and would risk importing the destination. **Rejected as premature:** any physical curvature/gravitation/gauge interpretation.

---

## 7. Recommended lift and justification

**Recommend L1 — formal boundary-filling relation — but do not execute it in this response.**

Reason: it introduces exactly the missing distinction between an unfilled cycle carrying algebraic holonomy and a declared boundary carrying a face-level evaluation. It is the smallest lift that addresses the next obstruction. It retains the existing records, requires no metric or ambient carrier, and can be verified finitely. L2 is useful but does not alone distinguish curvature-like local defect from global winding. L3 can localize or refine but does not supply the face/boundary distinction.

**Recommended status: PROPOSED, not licensed or performed. STOP before execution.**

---

## 8. At most one new operad — proposed, unexecuted

**Boundary-Evaluation Operad \(\partial\!\mathcal E\) (proposal):**

\[
\partial_3(c_{AB},c_{BC},c_{CA})
\mapsto
(f,\;K_f=c_{AB}+c_{BC}+c_{CA}),
\]

licensed only when the directed endpoints compose cyclically. Composition with edge-reversal inserts a minus sign. It produces a formal face/defect record, never a geometric curvature claim. No higher composition is granted without a separate license.

---

## 9. At most one new antibody

**Antibody “Holonomy \(\neq\) Geometric Curvature.”**

Reject any inference of the form:

\[
\text{nonzero loop comparison}\;\Longrightarrow\;\text{geometric curvature}
\]

unless a declared local face/boundary relation, a declared transport/comparison law, and an explicit geometric-coherence structure have all been supplied and verified.

---

## 10. Next-generation symbolic prompt

**RW-002: LICENSE ONE BOUNDARY RELATION?**

Input: the RW-001 records \(A,B,C\), records \(AB=1,BC=1,CA=1\), reversal, addition, and the certified rational residual \(3\).

Task: license **only** L1. Attach one formal face \(f\) with oriented boundary \(\partial f=A\to B+B\to C+C\to A\), define \(K(f)=\sum_{\partial f}c=3\), and verify:

1. orientation reversal changes the sign;
2. subdivision preserving additive sums leaves \(K(f)\) unchanged;
3. filled-face and unfilled-cycle completions remain distinguishable;
4. no assertion of geometric curvature, metric, transport coherence, dimension, or physical interpretation is made;
5. preserve L2 and L3 as alternatives without executing them.

Stop before adding any metric, geometric carrier, connection, gravitation, or gauge structure.

---

## Long-horizon assessment

The walk has reached a certified algebraic obstruction, not geometry. It can legitimately proceed to combinatorial boundary/incidence structure and discrete face evaluation. Geometric curvature still requires a declared geometric structure and coherence conditions; gravitation and gauge structure remain far beyond the licensed data. The unreached destination is not a failure; the exact non-potential certificate and the cycle/face distinction are acquisitions.