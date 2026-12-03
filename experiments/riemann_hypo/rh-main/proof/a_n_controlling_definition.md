# Finite classes \(\mathcal{A}_N^{\mathrm{slice}}\) and \(\mathcal{A}_N^{\square}\)

**AuthorityEffect:** None.  
**Cycle:** 040 / 040b / 049 / PR #204 mathematical repair
**Status:** DEFINED (two named classes); the real-even-square-to-slice density claim is REFUTED by the fixed-support counterexample below. The former CLOSED-in-H^s claim is WITHDRAWN. No silent change of controlling class.

## Problem this note fixes

C035/C040 called \(\mathcal{A}_N:=\mathcal{A}_N^{\square}\) the **controlling** bridge class and
superseded C34’s \(A_N:=P_{\log N}\). That language **collided** with A3-1 / A3-2, which use
the **full support-slice** of the continuum admissible class \(\mathcal{A}\). Two incompatible
objects were written under the same letter \(\mathcal{A}_N\).

This note **names both** and records what equality / density would still be required.

---

## 1. Support-slice class (A3 / B2–B3 track)

Let \(\mathcal{A}\) be the continuum Weil-admissible positive-type class used by the classical
criterion (even real test functions of positive type with the playpen regularity needed for
\(T\) and \(W_N\)). For integer \(N\ge 2\), \(L=\log N\):

\[
\boxed{
\mathcal{A}_N^{\mathrm{slice}}
:=
\bigl\{
F\in\mathcal{A}
:
\operatorname{supp} F\subset[-L,L]
\bigr\}.
}
\]

**Used by:**

- **A3-1:** if \(\operatorname{supp} F\subset[-L,L]\) then \(T(F)=W_N(F)\).
- **A3-2:** B1@\(N\) \(\Leftrightarrow\) Weil positivity of \(T\) on support width \(2L\)
  is an identity on **this** class (not a weaker surrogate).
- **BDG-01 / B2–B3:** compact-support exhaustion over slices \(\mathcal{A}_N^{\mathrm{slice}}\).

Graph node: `A_N_SLICE`.

---

## 2. Finite \(C^2\)-square subclass (SL-02 / Gram track)

For \(L_g=L/2\):

\[
\mathcal{G}_N
:=
\bigl\{
g\in C^2(\mathbb{R}):
g\text{ even},\;
\operatorname{supp} g\subset[-L_g,L_g]
\bigr\},
\]

\[
\boxed{
\mathcal{A}_N^{\square}
:=
\bigl\{
g*g:g\in\mathcal{G}_N
\bigr\}
\subset
\mathcal{V}_L.
}
\]

**Used by:**

- Recipe A / origin / even-cardinal **Gram** models;
- SL-02a/b density statements (as stated);
- mesh B1a-∀\(M\) experiments.

Graph node: `BDG_CLASS_SQUARE` (role: **square subclass**, not sole \(A_N\)).

---

## 3. Ambient positivity cone (not a bridge class)

\[
\mathcal{P}_L
:=
\bigl\{
F\in\mathcal{V}_L:\varphi_F\ge 0
\bigr\}
\quad\text{(SL-03a)}.
\]

Clearly \(\mathcal{A}_N^{\square}\subset\mathcal{P}_L\) when the Fourier conventions match.
\(\mathcal{P}_L\) is **not** the A3 support-slice and **not** the Gram target by itself.

C34 provisional wording “\(A_N:=P_{\log N}\)” remains **SUPERSEDED as a bridge class label**
(`SL03A_P_L_AS_BRIDGE_A_N`) — but supersession does **not** promote \(\mathcal{A}_N^{\square}\)
to replace \(\mathcal{A}_N^{\mathrm{slice}}\).

---

## 4. Inclusions and the missing bridge

Under standard playpen conventions (even positive-type \(F=g*g\) with \(g\in\mathcal{G}_N\)
admissible for \(\mathcal{A}\)):

\[
\mathcal{A}_N^{\square}
\;\subset\;
\mathcal{A}_N^{\mathrm{slice}}
\;\subset\;
\mathcal{A}.
\]

| Statement | Status |
|-----------|--------|
| \(W_N=T\) on \(\mathcal{A}_N^{\mathrm{slice}}\) | A3-1 / A3-2 (PROOF_CANDIDATE identities) |
| \(W_N\ge 0\) on all of \(\mathcal{A}_N^{\mathrm{slice}}\) | B1@\(N\) target for classical support window |
| \(W_N\ge 0\) on all of \(\mathcal{A}_N^{\square}\) | Subclass target; the inclusion alone proves no converse for this particular functional |
| \(\mathcal{A}_N^{\square}\) dense in \(\mathcal{A}_N^{\mathrm{slice}}\cap H^s\) | REFUTED for \(1/2<s<5/2\) by the simple-complex-zero counterexample in Sections 9–10; this is distinct from the origin-jet obstruction |
| Origin Recipe A dense in \(\mathcal{A}_N^{\square}\) in \(C^2\) | SL-02b-origin **OPEN / UNPROVED / BLOCKED_ON_SL02A_REPLACEMENT** (C35 proof VOID); SL-02a-origin **REFUTED** |

**Fail-closed rule:** The former assertion that `A_N_SQUARE_TO_SLICE_BRIDGE`
is CLOSED in \(H^s\) is WITHDRAWN. Continuity transfers positivity only along
an actually proved approximation; changing topology does not supply a
real-even convolution factor. A wider autocorrelation class is a separate
model change, not a relabelling of the existing Gram class.

---

## 5. Supersession table (corrected)

| Cycle | Stated class | Role | Status after C040b |
|-------|--------------|------|--------------------|
| 34 | \(A_N:=P_{\log N}\) | ambient cone used as if bridge | **SUPERSEDED as bridge label** |
| 35–40 | \(A_N:=\mathcal{A}_N^{\square}\) called “controlling” | square / Gram track | **RENAMED** — square subclass only; **not** sole controlling \(A_N\) |
| 39+ | \(\mathcal{A}_N^{\mathrm{slice}}\) | A3-1 / A3-2 / B2–B3 | **DEFINED** (support-slice) |
| 40b | dual naming + OPEN bridge | honesty repair | **CURRENT** |

Any future packet must **name which class** it uses (`slice` vs `square` vs `P_L`) and must not
overload the bare symbol \(\mathcal{A}_N\) without a local definition.

---

## 6. Density fence (unchanged substance)

Approximating \(\mathcal{A}_N^{\square}\) by origin Recipe A spline squares in \(C^2\) is
**blocked** (SL-02a-origin **REFUTED**; SL-02b-origin **OPEN / UNPROVED / BLOCKED_ON_SL02A_REPLACEMENT**;
C35 proof artifact **VOID**). Even-cardinal density is a
separate open ID (`EC_DENSITY_C2`), not a silent repair of SL-02.

---

## 7. Precise Formulation of \(\mathcal{A}_N^{\square}\) vs \(\mathcal{A}_N^{\mathrm{slice}}\) (Step 18)

Preserving the dual-class discipline established in Section 1 and Section 2:
- The support-slice class is:
  \[
  \mathcal{A}_N^{\mathrm{slice}} = \bigl\{ F \in \mathcal{A} : \operatorname{supp} F \subset [-L, L], \; F \text{ real even}, \; \widehat{F} \ge 0 \bigr\}, \quad L = \log N.
  \]
- The finite square subclass is:
  \[
  \mathcal{A}_N^{\square} = \bigl\{ g * g : g \in \mathcal{G}_N \bigr\}, \quad \mathcal{G}_N = \bigl\{ g \in C^2(\mathbb{R}) : g \text{ real even}, \; \operatorname{supp} g \subset [-L_g, L_g] \bigr\}, \quad L_g = L/2.
  \]
For any \(g \in \mathcal{G}_N\), the convolution \(F = g * g\) satisfies:
1. \(F(-x) = (g * g)(-x) = \int g(y) g(-x - y) dy = \int g(-y') g(y' - x) dy' = (g * g)(x) = F(x)\), so \(F\) is real and even.
2. \(\operatorname{supp} F \subset \operatorname{supp} g + \operatorname{supp} g \subset [-L_g - L_g, L_g + L_g] = [-L, L]\).
3. \(\widehat{F}(t) = |\widehat{g}(t)|^2 \ge 0\) on \(\mathbb{R}\).
4. \(F\in C^4(\mathbb{R})\): \(F^{(4)}=g''*g''\) is continuous for compactly supported \(g\in C^2\). This suffices for the local \(C^2\) admissibility requirement; the previous unsupported \(C^5\) implication is WITHDRAWN.

Hence the forward inclusion holds:
\[
\mathcal{A}_N^{\square} \subset \mathcal{A}_N^{\mathrm{slice}}.
\]
The converse relation—whether every \(F \in \mathcal{A}_N^{\mathrm{slice}}\) can be represented or approximated by elements of \(\mathcal{A}_N^{\square}\)—is the content of the square-to-slice bridge (`A_N_SQUARE_TO_SLICE_BRIDGE`).

---

## 8. Correct factorization import and withdrawal (Step 19)

**WITHDRAWN:** the former theorem asserted that every real-even positive-type
slice function has a real AND even half-support factor g with F=g*g. The
asserted symmetric root choice does not follow: conjugate symmetry of zeros
is not even multiplicity of each nonreal zero.

The correct half-support representation is an autocorrelation
\[
F=u*\widetilde u,\qquad \widetilde u(x)=\overline{u(-x)},\qquad
\operatorname{supp}u\subset[-L/2,L/2].
\]
For real-even F a real root can be selected, but a root that is simultaneously
real and even requires additional zero conditions. See Ehm, Gneiting and
Richards, *Convolution roots of radial positive definite functions with
compact support*, Theorem 2.1(b),(d), Transactions AMS 356 (2004), 4655–4685,
[doi:10.1090/S0002-9947-04-03502-0](https://doi.org/10.1090/S0002-9947-04-03502-0).
This is the named import; it does not give the estate's restricted square class.

On the entire-transform side the factorization is G(z)G*(z), where
G*(z)=overline(G(overline(z))), not a pointwise modulus-square identity
at arbitrary complex z. The earlier half-type argument based on that
pointwise identity is also WITHDRAWN. Half-support is supplied by the cited
factorization theorem under its hypotheses, not by that argument.

## 9. Constructive counterexample to a real-even square factor

Fix any L>0. Choose a,r>0 with a+8r<L and put
\[
b=\mathbf1_{[-r,r]}*\mathbf1_{[-r,r]}*
  \mathbf1_{[-r,r]}*\mathbf1_{[-r,r]},\qquad
u(x)=b(x-a/2)+2b(x+a/2),\qquad F=u*\widetilde u.
\]
Here b is real, even, compactly supported and C^2 (the fourfold box
convolution is a cubic spline). Thus u is C^2, with support inside
[-L/2,L/2]. The function F is real, even and C^4, has support inside
[-a-8r,a+8r], and is positive type. It meets the local C^2 playpen
admissibility requirements. Its Fourier decay below also places it in H^s
throughout the claimed window 1/2<s<5/2.

Use the ordinary entire Fourier transform, with the removable value at z=0:
\[
B(z)=\left(\frac{2\sin(rz)}{z}\right)^4,\qquad
\mathcal F F(z)=B(z)^2(5+4\cos(az)).
\]
For real t the last factor is at least 1. At
\[
z_\pm=\frac{\pi\pm i\log2}{a}
\]
it vanishes simply: cos(az_\pm)=-5/4 and sin(az_\pm) is nonzero.
All zeros of B are real, so B(z_\pm) is nonzero. Therefore the entire
transform of F has simple nonreal zeros.

If F=g*g for a real-even compactly supported g, its entire transform would
be \((\mathcal Fg)^2\). Every zero of an entire square has even multiplicity,
contradicting the simple zeros above. Thus F is in the slice but not in the
real-even square class. Division by F(0)>0 gives the same counterexample
with F(0)=1. No assertion about the sign of W_N(F) is used or obtained.

## 10. Fixed-support H^s non-density: the counterexample also blocks approximation

The obstruction is not merely a missing exact factor. Suppose, toward a
contradiction, that F_j=g_j*g_j from the declared square class converges to
the F above in H^s for some s>=0 for which F belongs to H^s. All F_j and F
are supported in [-L,L]. Hence, on every compact set of complex z,
\[
|\mathcal F F_j(z)-\mathcal F F(z)|
\le e^{L|\operatorname{Im}z|}\|F_j-F\|_{L^1}
\le e^{L|\operatorname{Im}z|}\sqrt{2L}\|F_j-F\|_{L^2}\longrightarrow0.
\]
Choose a small circle about z_+ containing exactly its one simple zero and
no boundary zero. Uniform convergence on that circle and Rouché's theorem
force \(\mathcal F F_j\) to have exactly one zero inside, counted with
multiplicity, for all sufficiently large j. But each \(\mathcal F F_j\) is an
entire square and therefore has an even total multiplicity of zeros in
that circle. This is a contradiction.

**Result:** the claimed square-to-slice density is REFUTED throughout
1/2<s<5/2. Fixed-support C^2 convergence also implies L^2 convergence, so it
is refuted there too, by this counterexample independently of any origin jet.
This is an analytic argument, not a Lean-mechanized theorem or a numerical
certificate. It proves a barrier to this exact real-even-square density
route, not a barrier to every positivity method and not a result about RH.

## 11. What can still be repaired without changing the conclusion by fiat

1. **Preserve the valid forward inclusion.** Every declared smooth real-even
   square is a positive-type slice function. No reverse implication follows.
2. **Retain the conditional transfer lemma.** If a specified family really
   approximates a specified target in a topology where W_N is continuous,
   nonnegativity passes to that target. Finite Gram positivity at sampled
   meshes is not positivity over the entire square class, and neither one
   supplies the refuted approximation of Section 10.
3. **A wider model is possible but separate.** Replacing g*g with
   u*tilde(u), with a real factor not required to be even (or a complex
   factor), respects the correct factorization theorem. Its finite basis,
   support-preserving approximation, quadratic forms and hypotheses must
   be declared and checked anew. No such change is silently adopted here.
4. **Keep the topology honest.** Unboundedness of f->f''(0) on H^s below
   its threshold removes one necessary-condition obstruction; it is not a
   density proof. The weighted Fourier-L4 norm used by the product estimate
   must not be identified with a Besov norm without a separate equivalence
   theorem. A finite numerical approximation cannot supply either theorem.
5. **Mechanization boundary.** SobolevEmbeddingCutoff.lean defines named
   predicates as inequalities on a natural-number parameter two_s. Its
   proofs establish those arithmetic predicates, not analytic Sobolev
   boundedness, a real-exponent density theorem, or the square-to-slice bridge.

The former Section 11 Bridge Closure Theorem and its unconditional positivity
transfer are WITHDRAWN and replaced by the counterexample and precisely
conditional transfer statement above. CLAIM-RH, I_N and any alternative
full-slice bridge retain their separately stated unresolved obligations.
