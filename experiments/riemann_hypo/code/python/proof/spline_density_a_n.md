# Spline density in \(\mathcal{A}_N\) (SL-02)

**AuthorityEffect:** None  
**Cycle:** 029  
**Status:** generator density in the formerly restricted G_N^0 is REFUTED
in C² (§2); its square-density proof is withdrawn, not thereby refuted.
The convolution continuity estimate remains valid.

**Fence:** Density of models is **not** positivity of \(W_N\), **not** RH, and does **not**
by itself upgrade sparse Gram certificates to all \(M\).

---

## 1. Spaces (precise)

Fix integer \(N\ge 2\). Set

\[
L_g:=\tfrac12\log N,
\qquad
L:=2L_g=\log N.
\]

### 1.1 Generators

\[
\mathcal{G}_N
:=
\bigl\{
g\in C^2(\mathbb{R})
:
g\text{ even},\;
\operatorname{supp} g\subset[-L_g,L_g]
\bigr\},
\]

norm \(\|g\|_{C^2(L_g)}=\|g\|_\infty+\|g'\|_\infty+\|g''\|_\infty\).

### 1.2 Positive-type test functions (Recipe A class)

\[
\mathcal{A}_N^{\square}
:=
\bigl\{
F=g*g
:
g\in\mathcal{G}_N
\bigr\}
\subset
\mathcal{A}_N
\subset
\mathcal{V}_L
\]

(convolution additive; \(\operatorname{supp} F\subset[-L,L]\) by Cycle 4).  
The finite Gram models lie in this square subclass (positive type via
\(\varphi=|\hat g|^2\)); they do not exhaust it at finite dimension.
The full support slice is the real-even positive-type C² class, not a
synonym for real-even squares. See `a_n_controlling_definition.md`.

### 1.3 Recipe A spline subspaces

For \(M\in\mathbb{N}_0\), let \(h=L_g/(M+4)\) and centers \(c_k=(k+2)h\) for \(k=0,\ldots,M\)
(playpen `EvenCubicBSplineBasis`). Define

\[
\psi_k(x)
=
B_3\Bigl(\frac{|x|-c_k}{h}\Bigr),
\qquad
\mathcal{S}^{\mathrm{g}}_{N,M}
:=
\operatorname{span}\{\psi_0,\ldots,\psi_M\}
\subset
\mathcal{G}_N,
\]

where \(B_3\) is the standard centered cubic B-spline (support \((-2,2)\), class \(C^2\)).
Margin \(2h\) at each end of \([0,L_g]\) ensures each \(\psi_k\) extends by zero as a global
\(C^2\) even function supported in \([-L_g,L_g]\).

\[
\mathcal{S}_{N,M}
:=
\bigl\{
g*g
:
g\in\mathcal{S}^{\mathrm{g}}_{N,M}
\bigr\}
\subset
\mathcal{A}_N^{\square}.
\]

(The Gram \(G_{N,M}\) is the quadratic form of \(W_N\) on coefficient space for \(g=\sum b_k\psi_k\),
not a linear space of \(F\); density is stated for the image class \(\mathcal{S}_{N,M}\) and
for generators \(\mathcal{S}^{\mathrm{g}}_{N,M}\).)

### 1.4 Structural gap: current centers force \(g(0)=0\)

For the playpen centers \(c_k=(k+2)h\) with \(h=L_g/(M+4)\), one has \(c_k\ge 2h\), hence

\[
\psi_k(0)
=
B_3\Bigl(\frac{c_k}{h}\Bigr)
=
B_3(k+2)
=
0
\quad\text{for all }k,
\]

because \(\operatorname{supp} B_3\subset(-2,2)\). Therefore

\[
\mathcal{S}^{\mathrm{g}}_{N,M}
\subset
\mathcal{G}_N^{0}
:=
\{g\in\mathcal{G}_N:g(0)=0\}
\]

for every \(M\). The subspace \(\mathcal{G}_N^{0}\) is **closed** of codimension 1 in
\(\mathcal{G}_N\), so \(\bigcup_M\mathcal{S}^{\mathrm{g}}_{N,M}\) **cannot** be dense in
full \(\mathcal{G}_N\) in any topology that controls the point value \(g(0)\) (including \(C^0\)).

**Cycle 29 numerical check:** \(\psi_k(0)=0\) for all basis functions; \(L^2\) projection of a
target with \(g(0)\neq 0\) keeps \(\mathrm{Linf}\) error \(\asymp |g(0)|\).

**Repair options (programme debt, not done this cycle):**

1. A restricted target must account for **both** missing jets; the old
   restriction to G_N^0 alone is insufficient (§2).
2. A basis enrichment requires its own density proof. Adding only the
   origin mode does not suffice in C²; the full even-cardinal family is
   distinct and is treated in `sl02_origin_density.md` §§8–9.

---

## 2. Classical cubic spline density (generators)

**Theorem A (cubic spline density in \(C^2\), classical).**  
Let \(I=[a,b]\) be a compact interval. Let \(f\in C^2(I)\). For mesh width \(h\to 0\), there
exist cubic spline functions \(s_h\) (order 4, global \(C^2\), knots spacing \(O(h)\)) such that

\[
\|f-s_h\|_{C^2(I)}
:=
\sum_{k=0}^{2}\|f^{(k)}-s_h^{(k)}\|_\infty
\to 0.
\]

*References (external CLASSICAL, not re-proved here):*
de Boor, *A Practical Guide to Splines* (Ch. on approximation power / quasi-interpolants);
Schumaker, *Spline Functions: Basic Theory* (Jackson-type estimates for splines);
Strang–Fix conditions for B-splines (polynomial reproduction degree \(\le 3\)).

**Effective rate (optional):** if \(f\in C^4(I)\), standard bounds give
\(\|f-s_h\|_{C^2}=O(h^2)\) (loss of two orders from order-4 approximation in \(C^0\)).

**Theorem B (SL-02a) — WITHDRAWN / REFUTED AS STATED IN C².**
The old claim was density in G_N^0={g∈G_N:g(0)=0}. But all literal
margin generators satisfy not only ψ_k(0)=0, but also ψ_k''(0)=0:
their centers have c_k≥2h and the cubic spline and its second derivative
vanish at the support endpoint 2. Hence every finite margin combination
has s''(0)=0, and so does every C² limit.

The note's own Cycle 29 target
\[
 g_\star(x)=x^2(L_g^2-x^2)_+^3
\]
is real even C_c² with support [-L_g,L_g], g_star(0)=0, and
\(g_\star''(0)=2L_g^6>0\). Therefore every margin combination satisfies
\(\|g_\star-s\|_{C^2}\ge2L_g^6\). This refutes the stated restricted
generator-density claim. Small sampled L² errors do not contradict this
C² counterexample.

**Invalid proof step withdrawn:** applying an unrestricted interval spline
approximation theorem did not establish approximation inside the imposed
zero-jet boundary subspace. Zero extension of C² interval data is C² only
if its second derivative also vanishes at the extension boundary. Density
in the narrower class with both g(0)=g''(0)=0 is not asserted by this edit.
The true even-cardinal family has a separate constructive density proof
under the new ID EC-C2-GENERATOR-REVIEW in `sl02_origin_density.md` §9.

## 3. Continuity of \(g\mapsto g*g\)

**Lemma C (bilinear convolution estimate).**  
For \(g,h\in\mathcal{G}_N\),

\[
\|g*h\|_{C^2(L)}
\le
K(L_g)\,\|g\|_{C^2(L_g)}\,\|h\|_{C^2(L_g)},
\]

with \(K(L_g)=O(L_g)\) elementary (e.g. \(K\le 6\cdot(2L_g+1)\) after writing
derivatives as convolutions of \(\{g,g',g''\}\) with \(\{h,h',h''\}\) and using
\(\|u*v\|_\infty\le\|u\|_1\|v\|_\infty\le 2L_g\|u\|_\infty\|v\|_\infty\)).

*Proof ingredients.*

\[
(g*h)(x)=\int g(y)h(x-y)\,dy,
\quad
\partial_x(g*h)=g*h'=g'*h,
\quad
\partial_x^2(g*h)=g*h''=g''*h=g'*h'.
\]

Each is bounded in \(L^\infty\) by \(2L_g\|g^{(i)}\|_\infty\|h^{(j)}\|_\infty\). Sum \(i,j\le 2\). \(\square\)

**Corollary D (continuity of the square map).**  
\(\Phi:\mathcal{G}_N\to\mathcal{V}_L\), \(\Phi(g)=g*g\) is (locally Lipschitz) continuous:

\[
\|\Phi(g)-\Phi(\tilde g)\|_{C^2(L)}
=
\|(g-\tilde g)*g + \tilde g*(g-\tilde g)\|_{C^2}
\le
K(L_g)
\bigl(\|g\|_{C^2}+\|\tilde g\|_{C^2}\bigr)
\|g-\tilde g\|_{C^2}.
\]

**Corollary E (SL-02b — former square-density claim, now OPEN).**
Let \(\mathcal{A}_N^{\square,0}:=\Phi(\mathcal{G}_N^{0})=\{g*g:g\in\mathcal{G}_N^{0}\}\).  
The claimed density of \(\bigcup_M\mathcal S_{N,M}\) in this square image
has no valid proof here after Theorem B is refuted.

*Withdrawn proof:* the former argument obtained g_M→g from the false
Theorem B and then applied the valid Corollary D. A valid continuous map
does not repair a false density premise.

**Image-level caution.** Failure of generator density alone does not prove
failure of density of its nonlinear square image. No such implication is
used here. Density of all real-even squares in the **full positive-type
slice** is separately refuted by `a_n_controlling_definition.md`.

---

## 4. Bridge corollaries (what density buys — and does not)

### 4.1 Dense positivity transfer (fixed \(N\), restricted class)

Assume, for a fixed \(N\):

1. **(B1a-∀M)** \(W_N\ge 0\) on \(\mathcal{S}_{N,M}\) for every \(M\);
2. **SL-01** continuity of \(W_N=T\) on \(\mathcal{V}_L\);
3. **SL-02** density in \(\mathcal{A}_N^{\square,0}\).

Then \(W_N\ge 0\) on \(\mathcal{A}_N^{\square,0}\).

**Still missing for B1 full:**  
- B1a for **all** \(M\);  
- basis repair or separate argument for generators with \(g(0)\neq 0\);  
- **all** \(N\).

### 4.2 Honest gap inventory

| Piece | Status after SL-02 |
|-------|--------------------|
| Density in \(\mathcal G_N^0\) / its square image | generator claim REFUTED; square-image claim OPEN |
| Density in full \(\mathcal{G}_N\) with **current** basis | **FALSE** (§1.4) |
| Continuity of \(T\) | PROOF_CANDIDATE (SL-01) |
| Gram PSD for all \(M\) at fixed \(N\) | OPEN |
| Uniformity in \(N\) (SL-04) | OPEN |
| RH | OPEN |

---

## 5. Numerical witness (Cycle 29, EXPERIMENTAL)

\(N=5\), \(L_g=\tfrac12\log 5\), \(L^2\) mass-matrix projection onto Recipe A basis.

| Target | Observation as \(M\uparrow\) |
|--------|------------------------------|
| \(g(x)=x^2(L_g^2-x^2)_+^3\) (\(g(0)=0\)) | \(\mathrm{L2_{rel}}: 0.122\to 0.00024\) (\(M=1\to 48\)); \(\mathrm{Linf_{rel}}\) similarly \(\searrow\) |
| \(g(x)=(L_g^2-x^2)_+^3\) (\(g(0)=L_g^6\neq 0\)) | \(\mathrm{Linf}\) stuck at \(\lvert g(0)\rvert\); basis values at \(0\) are identically \(0\) |

**Verdict:** `SL02_DENSITY_ON_G0_WITNESS_OK_BASIS_FORCES_G0`

---

## 6. Claims

| ID | Claim | Status |
|----|-------|--------|
| SL-02a | \(\bigcup_M\mathcal S^{\mathrm g}_{N,M}\) dense in \(\mathcal G_N^0\) | REFUTED IN C² (§2) |
| SL-02a-full | same dense in full \(\mathcal{G}_N\) with current centers | **FALSE** |
| SL-02b | \(\bigcup_M\mathcal S_{N,M}\) dense in \(\mathcal A_N^{\square,0}\) | OPEN; former proof withdrawn |
| SL-02-C | \(\Phi(g)=g*g\) continuous \(\mathcal{G}_N\to\mathcal{V}_L\) | PROOF_CANDIDATE |
| SL-02-gap | current Recipe A basis \(\subset\{g(0)=0\}\) | **EXPERIMENTAL** / elementary |
| SL-02 ⇏ B1a∀M | density does not certify all Grams | DEFINED |
| CLAIM-RH | RH | OPEN |

---

## 7. Supersession (Cycles 30–35)

**QA-20 / origin mode** added \(\psi_\star(0)=\tfrac23\neq 0\).  
**WITHDRAWN:** the Cycle 35 claim of full origin-mode generator density was
refuted in Cycle 40; its square-density proof is void. See
`proof/sl02_origin_density.md` for the preserved counterexample and the
distinct new even-cardinal generator proposition.

The support/value observations and convolution estimates above survive;
the former margin-only restricted density claim does not.

**Current obligations:** all-dimension positivity and a valid transfer to
the full slice. The real-even-square-to-slice density transfer is refuted.
