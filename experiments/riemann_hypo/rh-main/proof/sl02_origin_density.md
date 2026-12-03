# SL-02-origin — Density of origin-mode splines in \(\mathcal{G}_N\) / \(\mathcal{A}_N^{\square}\)

**AuthorityEffect:** None  
**Cycle:** 035 (stated) / **040 (operator red-team)** / **040b (OMC quantifier repair)**  
**Status:**

| ID | Status |
|----|--------|
| SL-02a-origin | **`REFUTED_AS_STATED_IN_C2`** |
| SL-02b-origin | **`OPEN` / `UNPROVED` / `BLOCKED_ON_SL02A_REPLACEMENT`** (C35 proof void; **not** REFUTED) |

**Fence:** Density is **not** Gram PSD, **not** B1a-∀\(M\), **not** RH.  
**Do not** silently repair under the same claim IDs. Any recovery needs a **new** theorem ID
(candidate: even-cardinal basis density — not authorized here).

---

## 0. Setup

Fix integer \(N\ge 2\). Set

\[
L_g:=\tfrac12\log N,
\quad
L:=\log N=2L_g.
\]

### 0.1 Generators and positive-type classes

\[
\mathcal{G}_N
:=
\bigl\{
g\in C^2(\mathbb{R}):
g\text{ even},\;
\operatorname{supp} g\subset[-L_g,L_g]
\bigr\},
\quad
\|g\|_{C^2(L_g)}
=
\sum_{k=0}^{2}\|g^{(k)}\|_\infty.
\]

\[
\mathcal{A}_N^{\square}
:=
\Phi(\mathcal{G}_N)
=
\bigl\{
g*g:g\in\mathcal{G}_N
\bigr\}
\subset
\mathcal{V}_L,
\qquad
\Phi(g):=g*g.
\]

\[
\mathcal{P}_L
:=
\bigl\{
F\in\mathcal{V}_L:\varphi_F\ge 0
\bigr\}
\quad\text{(SL-03a)},
\qquad
\mathcal{A}_N^{\square}
\subset
\mathcal{P}_L.
\]

**Class fence (C040b):** \(\mathcal{A}_N^{\square}\) is the **finite \(C^2\)-square subclass**.
It is **not** identical a priori to the **support-slice**
\(\mathcal{A}_N^{\mathrm{slice}}=\{F\in\mathcal{A}:\operatorname{supp} F\subset[-L,L]\}\)
used by A3-1 / A3-2. See `proof/a_n_controlling_definition.md`.

### 0.2 Origin-mode spline spaces (QA-20 / playpen)

For \(M\in\mathbb{N}_0\), \(h_M=L_g/(M+4)\), margin centers \(c_k^{\mathrm{m}}=(k+2)h_M\)
(\(k=0,\ldots,M\)), and origin center \(0\):

\[
\psi_\star(x)=B_3(x/h_M),
\qquad
\psi_k^{\mathrm{m}}(x)=B_3\bigl((|x|-c_k^{\mathrm{m}})/h_M\bigr),
\]

\[
\mathcal{S}^{\mathrm{g,ori}}_{N,M}
:=
\operatorname{span}
\bigl\{
\psi_\star,\psi_0^{\mathrm{m}},\ldots,\psi_M^{\mathrm{m}}
\bigr\}
\subset
\mathcal{G}_N,
\qquad
\dim = M+2.
\]

\[
\mathcal{S}^{\mathrm{ori}}_{N,M}
:=
\Phi\bigl(\mathcal{S}^{\mathrm{g,ori}}_{N,M}\bigr)
=
\bigl\{
g*g:g\in\mathcal{S}^{\mathrm{g,ori}}_{N,M}
\bigr\}.
\]

**Union (no mesh limit built in):**

\[
U_N^{\mathrm{g,ori}}
:=
\bigcup_{M\ge 0}
\mathcal{S}^{\mathrm{g,ori}}_{N,M}.
\]

Membership in \(U_N^{\mathrm{g,ori}}\) means “some finite \(M\)”, **not** “\(h\to 0\)”.

**Origin check (elementary):** \(\psi_\star(0)=B_3(0)=\tfrac23\neq 0\), so
\(\mathcal{S}^{\mathrm{g,ori}}_{N,M}\not\subset\mathcal{G}_N^{0}\).  
(Margin-only span remains inside \(\mathcal{G}_N^{0}\) — Cycle 29 gap, SUPERSEDED for
origin mode.)

Code: `EvenCubicBSplineBasis(L=L_g, M=M, mode="origin")`.

---

## 1. Classical cubic spline density

**Theorem A (CLASSICAL).**  
Let \(I=[a,b]\). For \(f\in C^2(I)\) and mesh size \(h\to 0\), there exist cubic splines
\(s_h\) (order 4, global class \(C^2\), knot spacing \(O(h)\)) with

\[
\|f-s_h\|_{C^2(I)}\to 0.
\]

If \(f\in C^4(I)\), standard Jackson estimates give \(\|f-s_h\|_{C^2}=O(h^2)\).

*External anchors (not re-proved):* de Boor, *A Practical Guide to Splines*
(approximation power / quasi-interpolants); Schumaker, *Spline Functions: Basic Theory*;
Strang–Fix conditions (polynomials of degree \(\le 3\) reproduced by cubic B-splines).

**Former Corollary A′ (endpoint handling) — proof withdrawn.**
If \(f\in C^2(I)\) satisfies \(f=f'=0\) at both endpoints of \(I\), the same \(C^2\)
approximation holds with splines that also vanish to first order at the endpoints
(margin \(2h\) outside the extreme knots, or equivalent endpoint handling for \(B_3\)).

The former justification claimed that these two endpoint conditions make
the zero extension globally C². That additionally requires f''=0 at the
endpoints. An abstract closed condition does not show approximation by a
particular constrained basis. The exact compact-support construction used
in the new proposition is supplied in §9 instead.

---

## 2. Generator density — origin mode (SL-02a-origin) — **REFUTED in \(C^2\)**

**Theorem B (SL-02a-origin) — CLAIM AS STATED (C35):**  
For each fixed \(N\ge 2\),

\[
U_N^{\mathrm{g,ori}}
=
\bigcup_{M\ge 0}
\mathcal{S}^{\mathrm{g,ori}}_{N,M}
\quad\text{is dense in}\quad
\mathcal{G}_N
\quad\text{for}\quad
\|\,\cdot\,\|_{C^2(L_g)}.
\]

**Status:** **`REFUTED_AS_STATED_IN_C2`** (Cycle 040; quantifier repair C040b).

### 2.1 Origin-jet identity (elementary, playpen basis)

Implementation: origin generator \(\psi_\star(x)=B_3(x/h_M)\); margin centers \(c_k\ge 2h_M\).

At the origin:

\[
\psi_\star(0)=\tfrac23,
\qquad
\psi_\star''(0)=-\frac{2}{h_M^2},
\]

and every margin mode with \(c_k\ge 2h_M\) satisfies

\[
\psi_k(0)=0,
\qquad
\psi_k''(0)=0.
\]

Hence **every** \(s\in\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) obeys the **mesh-dependent jet lock**

\[
\boxed{
s''(0)=-\frac{3}{h_M^2}\,s(0)
}
\qquad\bigl(h_M=L_g/(M+4)\bigr).
\]

**Ratio form.** If \(s(0)\ne 0\),

\[
\frac{s''(0)}{s(0)}
\in
R_N
:=
\Bigl\{
-\frac{3(M+4)^2}{L_g^2}
:
M\in\mathbb{N}_0
\Bigr\}
\subset
(-\infty,0).
\]

Properties of \(R_N\) used below:

1. \(R_N\) is countable and **discrete in \(\mathbb{R}\)** (isolated points).
2. \(\inf_{r\in R_N}|r|
   =
   3\cdot 16/L_g^2
   =
   48/L_g^2
   >0\)
   (attained at \(M=0\)).
3. As \(M\to\infty\), elements of \(R_N\) tend to \(-\infty\); \(R_N\) has **no finite
   accumulation point** in \(\mathbb{R}\).
4. Therefore \(\overline{R_N}\cap\mathbb{R}=R_N\) (closed in \(\mathbb{R}\)).

### 2.2 Counterexample to \(C^2\) density (quantifier-correct)

**Ledger ID:** `CX_ORIGIN_JET_C2` (display alias `CX-ORIGIN-JET-C2`).

**Proposition (CX_ORIGIN_JET_C2).**  
\(U_N^{\mathrm{g,ori}}\) is **not** dense in \(\mathcal{G}_N\) under \(\|\cdot\|_{C^2(L_g)}\).

**Permanent kill-test fixture (explicit target, not “any \(g(0)\ne 0\)”).**  
Fix one even \(g_\star\in\mathcal{G}_N\) with

\[
g_\star(0)=1,
\qquad
g_\star''(0)=0
\]

(e.g. a smooth compactly supported even plateau/bump on \([-L_g,L_g]\) rescaled so the
value at \(0\) is \(1\)). Ledger row: `CX_ORIGIN_JET_C2` fixture \(g_\star\).

**Proof (uniform lower bound — no \(h\to 0\)).**  
For every \(M\ge 0\), \(h_M=L_g/(M+4)\le L_g/4\). Hence for every
\(s\in U_N^{\mathrm{g,ori}}\) with \(s(0)\ne 0\),

\[
\bigl|s''(0)\bigr|
=
\frac{3\,|s(0)|}{h_M^2}
\ge
\frac{3\,|s(0)|}{(L_g/4)^2}
=
\frac{48}{L_g^2}\,|s(0)|.
\]

Suppose \(s_j\to g_\star\) in \(\|\cdot\|_{C^2}\). Then \(s_j(0)\to 1\) and \(s_j''(0)\to 0\).
For large \(j\), \(|s_j(0)|\ge 1/2\), so

\[
\bigl|s_j''(0)\bigr|
\ge
\frac{48}{L_g^2}\cdot\frac12
=
\frac{24}{L_g^2}
>0,
\]

which cannot tend to \(0\). Contradiction. Therefore \(U_N^{\mathrm{g,ori}}\) is not dense
in \(\mathcal{G}_N\). \(\square\)

**Equivalent ratio form.** The same obstruction is that
\(s''(0)/s(0)\in R_N\) whenever \(s(0)\ne 0\), \(R_N\) is closed and discrete in \(\mathbb{R}\),
and \(g_\star''(0)/g_\star(0)=0\notin R_N\).

**Quantifier note (why the C040 draft was invalid).**  
Membership \(s\in U_N^{\mathrm{g,ori}}\) only means some finite \(M\). It does **not** force
\(h_M\to 0\). Writing “any \(g(0)\ne 0\)” was also wrong: an origin basis function itself has
nonzero value and finite second derivative and already lives in the union. The kill test is
the **specific incompatible jet** \((g_\star(0),g_\star''(0))=(1,0)\), not every nonzero value.

**Do not** claim the result for arbitrary \(g(0)\ne 0\) without checking \(g''(0)/g(0)\notin R_N\).

### 2.3 What remains true / open

| Statement | Status |
|-----------|--------|
| Margin-only density in \(\mathcal{G}_N^{0}=\{g(0)=0\}\) (C29) | REFUTED in C² by the missing second jet; see §8 and `spline_density_a_n.md` |
| Origin mode repairs \(g(0)=0\) *pointwise* | true at \(x=0\) value only |
| Origin Recipe A span dense in full \(\mathcal{G}_N\) in \(C^2\) | **REFUTED** (`CX_ORIGIN_JET_C2`) |
| Density in a weaker topology (e.g. \(C^0\) / \(L^2\)) | **not claimed** here |
| EvenCardinalCubicBasis density in the C² generator target | PROOF_CANDIDATE under new ID EC-C2-GENERATOR-REVIEW (§9), not SL-02a-origin |

**Contrast (margin, SUPERSEDED for full \(\mathcal{G}_N\)):**  
The old C29 Theorem B claimed density in \(\mathcal G_N^0\), but also
missed the margin-only second-jet constraint and is withdrawn there.

---

## 3. Square map and square density (SL-02b-origin, SL-02-C)

**Lemma C (SL-02-C, from C29).**  
\(\Phi:\mathcal{G}_N\to\mathcal{V}_L\), \(\Phi(g)=g*g\) is continuous (locally Lipschitz):

\[
\|\Phi(g)-\Phi(\tilde g)\|_{C^2(L)}
\le
K(L_g)
\bigl(\|g\|_{C^2}+\|\tilde g\|_{C^2}\bigr)
\|g-\tilde g\|_{C^2},
\]

with \(K(L_g)=O(L_g)\) from
\(\partial^j(g*h)\in\{g^{(a)}*h^{(b)}:a+b=j\le 2\}\) and
\(\|u*v\|_\infty\le 2L_g\|u\|_\infty\|v\|_\infty\).

**Theorem D (SL-02b-origin) — CLAIM AS STATED (C35):**

\[
\bigcup_{M\ge 0}
\mathcal{S}^{\mathrm{ori}}_{N,M}
\quad\text{is dense in}\quad
\mathcal{A}_N^{\square}
\quad\text{for}\quad
\|\,\cdot\,\|_{C^2(L)}.
\]

**Status:** **`OPEN` / `UNPROVED` / `BLOCKED_ON_SL02A_REPLACEMENT`**.  
**Not** `REFUTED_AS_STATED`. Failure of generator density does not by itself kill density of
nonlinear images under \(\Phi(g)=g*g\).

### 3.1 Invalid C35 proof (void — do not cite)

The following argument is **invalid** and is recorded only as a dead proof:

> *Invalid sketch.* Let \(F=g*g\) with \(g\in\mathcal{G}_N\). Theorem B \(\Rightarrow\) sequence
> \(g_M\in\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) with \(g_M\to g\) in \(C^2\).  
> Lemma C \(\Rightarrow\) \(\Phi(g_M)\to\Phi(g)=F\).

**Why void:** Theorem B is false (`CX_ORIGIN_JET_C2`). Continuity of \(\Phi\) cannot
restore a false generator-density premise. \(\Phi\) is non-injective and may erase
generator-level jet locks at the square level. **No QED marker** attaches to this sketch.

### 3.2 What is still open

Refuting generator density does **not** automatically refute square density: there might
exist \(g_M\in\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) with \(\Phi(g_M)\to\Phi(g)\) even when
\(g_M\not\to g\) in \(C^2\). That needs a separate argument or a square-level counterexample.

- SL-02b-origin: **OPEN / UNPROVED**
- Bridge use for B1b transfer through SL-02b-origin: **BLOCKED**
- EvenCardinal C² generator recovery: the separate new proposition
  EC-C2-GENERATOR-REVIEW is in §9; it does not reinstate origin-mode density.
- do **not** mark SL-02b `REFUTED_AS_STATED` without a square-level counterexample

---

## 4. Relation to \(\mathcal{P}_L\), support-slice, and bridge classes

### 4.1 What is **not** claimed

**SL-02-P (not asserted).**  
Density of \(\mathcal{A}_N^{\square}\) in all of \(\mathcal{P}_L\) in the \(C^2\) topology.

*Current result.* This whole-slice real-even-square density is refuted by
`a_n_controlling_definition.md` §§9–10. General positive type does not
give a compact real-even square root; it gives a different autocorrelation
factorization under the corresponding theorem's hypotheses.

### 4.2 Dual finite classes (C040b honesty)

| Class | Definition | Used by |
|-------|------------|---------|
| \(\mathcal{A}_N^{\mathrm{slice}}\) | \(\{F\in\mathcal{A}:\operatorname{supp} F\subset[-L,L]\}\) | A3-1, A3-2, B2/B3 support exhaustion |
| \(\mathcal{A}_N^{\square}\) | \(\{g*g:g\in\mathcal{G}_N\}\) | SL-02, Recipe A / Gram models |

- \(\mathcal{A}_N^{\square}\subset\mathcal{A}_N^{\mathrm{slice}}\) under standard Weil-admissible
  conventions for \(\mathcal{A}\) (even positive-type with \(C^2\) control).
- **A3-2 exact equivalence** “B1@\(N\) \(\Leftrightarrow\) Weil positivity on support width
  \(2\log N\)” is stated for \(\mathcal{A}_N^{\mathrm{slice}}\), **not** automatically for
  \(\mathcal{A}_N^{\square}\) alone.
- Positivity on \(\mathcal{A}_N^{\square}\) implies positivity on a subclass only.
  Lifting to \(\mathcal{A}_N^{\mathrm{slice}}\) needs an **explicit density / equality bridge**
  (`A_N_SQUARE_TO_SLICE_BRIDGE`). Its fixed-support equality/density route
  is REFUTED; another positivity-transfer argument remains OPEN. See
  `proof/a_n_controlling_definition.md`.

### 4.3 Dense positivity transfer (fixed \(N\)) — conditional schema only

**If** all of the following hold:

1. **(B1a-∀\(M\))** \(W_N\ge 0\) on \(\mathcal{S}^{\mathrm{ori}}_{N,M}\) for every \(M\);
2. **SL-01** continuity of \(W_N\) on \(\mathcal{V}_L\);
3. **SL-02b-origin** density in \(\mathcal{A}_N^{\square}\) (currently
   **BLOCKED_ON_SL02A_REPLACEMENT**);
4. **square→slice bridge** (currently **OPEN**);

**then** \(W_N\ge 0\) on \(\mathcal{A}_N^{\mathrm{slice}}\).  
Items 3–4 are **not** available under origin Recipe A as of C040b. Old B1 transfer
through SL-02b-origin is **BLOCKED**.

**Still missing for B1 full / RH:** B1a-∀\(M\), all \(N\) (SL-04), continuum Weil.

---

## 5. Explicit residual gaps (honest)

| Item | Status |
|------|--------|
| Theorem A classical cubic density | CLASSICAL (cited) |
| Origin-jet identity \(s''(0)=-(3/h_M^2)s(0)\) | **ESTABLISHED** (elementary) |
| SL-02a-origin full \(\mathcal{G}_N\) density in \(C^2\) | **`REFUTED_AS_STATED_IN_C2`** |
| CX_ORIGIN_JET_C2 quantifier-correct proof | **ESTABLISHED** (C040b) |
| SL-02b-origin density in \(\mathcal{A}_N^{\square}\) | **`OPEN` / `UNPROVED` / `BLOCKED_ON_SL02A_REPLACEMENT`** |
| C35 SL-02b proof ending in QED | **VOID** (false premise) |
| B1 transfer via SL-02b-origin | **BLOCKED** |
| SL-02-C continuity of \(\Phi\) | PROOF_CANDIDATE (C29) |
| Density of \(\mathcal{A}_N^{\square}\) in \(\mathcal{P}_L\) | REFUTED for fixed-support C² and the claimed H^s window |
| Square→slice positivity bridge | **OPEN** |
| B1a-∀\(M\) | OPEN |
| SL-04 / ∀\(N\) | OPEN |
| CLAIM-RH | OPEN |

---

## 6. Claims

| ID | Claim | Status |
|----|-------|--------|
| SL-02a-origin | \(\bigcup_M\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) dense in full \(\mathcal{G}_N\) in \(C^2\) | **`REFUTED_AS_STATED_IN_C2`** |
| CX_ORIGIN_JET_C2 | Origin-jet ratio set \(R_N\) blocks \(C^2\) density | **ESTABLISHED** |
| SL-02b-origin | \(\bigcup_M\mathcal{S}^{\mathrm{ori}}_{N,M}\) dense in \(\mathcal{A}_N^{\square}\) | **`OPEN` / `UNPROVED` / `BLOCKED_ON_SL02A_REPLACEMENT`** |
| SL-02a-full (origin) | synonym of SL-02a-origin | **`REFUTED_AS_STATED_IN_C2`** |
| SL-02a-full (margin) | dense in full \(\mathcal{G}_N\) with margin centers | **FALSE** (C29) |
| Bridge square class | \(\mathcal{A}_N^{\square}\) for Gram / SL-02 track | DEFINED (subclass; not sole \(A_N\)) |
| Support-slice class | \(\mathcal{A}_N^{\mathrm{slice}}\) for A3-1/A3-2 | DEFINED (C39) |
| SL-02-P | \(\mathcal{A}_N^{\square}\) dense in \(\mathcal{P}_L\) | REFUTED by the fixed-support counterexample |
| SL-02 ⇏ B1a∀M | density ≠ all Grams PSD | DEFINED |
| CLAIM-RH | RH | OPEN |

---

## 7. Dependency for B1 (updated, fail-closed)

\[
\underbrace{\text{B1a-}\forall M}_{\text{OPEN}}
+
\underbrace{\text{SL-02b-origin}}_{\text{BLOCKED}}
+
\underbrace{\text{SL-01}}_{\text{continuity}}
+
\underbrace{\text{square}\to\text{slice bridge}}_{\text{OPEN}}
\;\Longrightarrow\;
W_N\ge 0
\text{ on }
\mathcal{A}_N^{\mathrm{slice}}.
\]

Still for each fixed \(N\); SL-04 separate. **Not RH.** Under origin Recipe A, the chain
is **BLOCKED** at SL-02a (refuted) / SL-02b (unproved, no valid proof).

---

## 8. PR #204 correction: the even-cardinal family has different jets

**WITHDRAWN:** the previous §8 claimed that all even-cardinal cubic splines
obey the origin+margin identity and that changing to H^s was necessary.
It tested the wrong family. In `src/bspline_basis.py`, the implemented
`EvenCardinalCubicBasis` includes
\[
 e_0(x)=B_3(x/h),\qquad
 e_1(x)=B_3(x/h-1)+B_3(x/h+1).
\]
Since B_3(0)=2/3, B_3''(0)=−2, B_3(1)=1/6, and B_3''(1)=1,
\[
 e_0(0)=2/3,\quad e_0''(0)=-2/h^2,\qquad
 e_1(0)=1/3,\quad e_1''(0)=2/h^2.
\]
Thus e_1''(0)/e_1(0)=+6/h², not −3/h². In fact e_0+e_1 has value one
and second derivative zero at the origin. The two jet vectors are linearly
independent. This is an exact basis calculation, not a finite-difference
estimate; it refutes the claimed universal jet lock for this family.

The valid negative result `CX_ORIGIN_JET_C2` remains about origin+margin
centers 0 and c≥2h only. The restricted margin-only C29 claim also requires
correction: every margin mode has both value and second derivative zero at
the origin, so it cannot be C²-dense in the class defined only by g(0)=0.
See `spline_density_a_n.md` for the explicit counterexample.

**WITHDRAWN:** the previous `EC-DENSITY-HS` proof by unbounded derivative
evaluation and a claimed Besov identification. The actual weighted Fourier
norm is given in `t_continuity_modulus.md` §12. Unbounded evaluation on a
whole Sobolev space is not a density argument in that generator norm.

## 9. EC-C2-GENERATOR-REVIEW: density of the implemented even-cardinal generators

**Status:** PROOF_CANDIDATE, analytic proof below; not Lean-formalized.
This is a new, distinct statement about the actual full even-cardinal
family, not a reinstatement of SL-02a-origin.

Fix L_g>0. At level j≥0 the implementation has
\[
 h_j=L_g/2^{j+2},\qquad K_j=L_g/h_j-2,
 \qquad e_0^{h_j}=B_3(x/h_j),\quad
 e_k^{h_j}=B_3(x/h_j-k)+B_3(x/h_j+k)\ (1\le k\le K_j).
\]
**Proposition.** The union of these real generator spans is dense in
G_N={real even C_c² functions supported in [-L_g,L_g]} in the C² norm.
Consequently their square images are dense in A_N^square in C², using the
convolution estimate in §3. This is **not** density in the full slice.

*Proof.* Let B_m be the (m+1)-fold convolution of the unit-integral box on
[-1/2,1/2], for m=1,2,3. These centered splines are nonnegative, supported
in [−(m+1)/2,(m+1)/2], and their integer translates sum to one. The latter
identity follows first for the box almost everywhere and then under each
convolution; for m≥1 continuity makes it pointwise. Differentiating a box
convolution gives
\[
 B_m'(u)=B_{m-1}(u+1/2)-B_{m-1}(u-1/2),\qquad m=2,3.
\]
In particular this B_3 is the piecewise cubic used by the implementation.

For an even compactly supported C² function f define the finite sum
\[
 Q_h f(x)=\sum_{k\in\mathbb Z}f(kh)B_3(x/h-k).
\]
Let ω_v(δ)=sup_{|x−y|≤δ}|v(x)−v(y)|. Partition of unity and support give
\[
 \|Q_hf-f\|_\infty\le\omega_f(2h).
\]
Reindexing the derivative formula gives
\[
 (Q_hf)'(x)=\sum_k\frac{f(kh)-f((k-1)h)}h B_2(x/h-k+1/2),
\]
\[
 (Q_hf)''(x)=\sum_k\frac{f(kh)-2f((k-1)h)+f((k-2)h)}{h^2}
                               B_1(x/h-k+1).
\]
The first coefficient is the average of f' between (k−1)h and kh.
The second is the double average of f''((k−u−v)h) for u,v∈[0,1].
For each nonzero spline weight, all points of the corresponding average
are within 2h of x. The weights are nonnegative and sum to one, so
\[
 \|(Q_hf)'-f'\|_\infty\le\omega_{f'}(2h),\qquad
 \|(Q_hf)''-f''\|_\infty\le\omega_{f''}(2h).
\]
All three moduli tend to zero. This proves C² convergence with explicit
derivative error bounds, not merely convergence of sampled values.

It remains to keep every generator inside the implemented boundary.
For the target g put f_α(x)=g(x/α), 0<α<1. Then f_α is even, supported
in [−αL_g,αL_g], and f_α→g in C² as α↑1. For r=0,1,2 an explicit bound is
\[
 \|f_\alpha^{(r)}-g^{(r)}\|_\infty
 \le |\alpha^{-r}-1|\|g^{(r)}\|_\infty
       +\omega_{g^{(r)}}((1-\alpha)L_g/\alpha),
\]
using the zero extension of g and its derivatives. Given a target error,
choose α near enough to one, then choose a dyadic h=h_j small enough that
2h<(1−α)L_g and the three modulus errors above have the required sum.
Whenever f_α(kh)≠0, |k|h≤αL_g<L_g−2h, hence |k|≤K_j. The symmetry
f_α(kh)=f_α(−kh) therefore writes Q_hf_α exactly in the implemented span
of e_0,...,e_K. Each included cubic has support in [-L_g,L_g] and is
C² across its support endpoints. This proves the proposition. \(\square\)

**Boundary of this repair.** This proposition proves C² density for the
specified C² generator target. It does not identify a completion of that
target in the broader weighted Fourier norm, nor prove density for every
general L² autocorrelation factor. Its square-image conclusion stops at
A_N^square. The independent simple-complex-zero counterexample still
refutes fixed-support real-even-square density in A_N^slice.
