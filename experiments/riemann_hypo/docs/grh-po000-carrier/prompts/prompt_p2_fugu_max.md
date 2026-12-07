# Attempt P2 (`fugu-max`, `high`): Automorphic Lax–Phillips / Zagier–Hecke / Lattice Arithmetic Carrier for `PO-000`

## Exact Task

**Exhibit a concrete arithmetic carrier $(X_\chi, \|\cdot\|_\chi, U_\chi, \Pi_\chi)$ constructed solely from prime/automorphic data — not assumed — where `PO-000`'s hypotheses hold and `htrivial` does not place off-line zeros outside the norm domain (the same gap isolated in `grh-fugu-attempt2` and `grh-projection`).**

Work across every Dirichlet character $\chi \bmod q$ (explicitly covering modulus $1$ / $\zeta(s)$, complex characters $\chi \neq \bar\chi$, principal $\chi_0$, and primitive-to-imprimitive deflation on $\Re s > 0$).

---

## Exact Formal Hypotheses of `PO-000` (`atlas/papers/003_projection_obstruction/010_projection_obstruction`)

1. **Positive-Definite Normed/Hilbert Carrier `(X_χ, ‖·‖_χ)`** built strictly from automorphic/arithmetic data (NOT assumed, NOT indefinite).
2. **Concrete Contraction/Unitary Semigroup `U_χ(u)` & Retraction `Π_χ` (`po000_l001_projection_transfer.lean`):**
   - `‖U_χ(u)‖ ≤ 1`, `Π_χ ∘ Π_χ = Π_χ`, `‖Π_χ x - Π_χ y‖ ≤ L ‖x - y‖` (so `transfer_of_lipschitz` holds: `C Π_χ x ≥ C Π_χ y - (1 + L) ‖x - y‖`).
3. **Observer Visibility & `htrivial` (`po000_l004_observer_visibility.lean`):**
   - Contractive maps `obs a e : F_e → V_{a,e}` (`‖obs a e v‖ ≤ ‖v‖`) satisfying `htrivial`: `∀ e v, (∀ a, e ∈ E^a → obs a e v = 0) → v = 0`, so `AllGreen Δ → rawNorm Δ = 0`.
4. **No Domain Exile:** Every nontrivial strip zero $\rho \in (0, 1) + i\mathbb{R}$ — **BOTH $\rho$ AND $1 - \bar\rho$** — MUST map to a genuine **in-domain, finite-norm, nonzero** vector inside $X_\chi$ (NOT $\infty$-norm outside $L^2$, NOT a non-$L^2$ Maass–Selberg resonance $E(\cdot, \rho/2)$, and NOT losing $1-\bar\rho$ outside $L^2(0,1]$ as in Beurling–Nyman).

---

## Route Focus for Attempt P2 (Automorphic Lax–Phillips Scattering, Zagier Toroidal Forms, & Finite-Dimensional Automorphic Lattice Carriers)

Do NOT repeat single-character Weil positivity, broken mid-point cancellation, or unweighted $L^2(\mathbb{R}_+)$! Instead, attack **TWO genuinely automorphic constructions** that actually put **BOTH $\rho$ and $1-\bar\rho$ strictly inside a positive-definite Hilbert/Banach norm domain**:

### Construction 1 — Automorphic Lax–Phillips Scattering Carrier on $\Gamma_0(q)\backslash\mathbb{H}$ (Twisted by $\chi$)
Start cleanly at modulus $1$ ($\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$, scattering matrix $\phi(s) = \frac{\xi(2s-1)}{\xi(2s)}$) and extend explicitly to $\Gamma_0(q)\backslash\mathbb{H}$ with nebentypus/character $\chi$ (handling complex $\chi \neq \bar\chi$, principal $\chi_0$, and imprimitive deflation):
- In Lax–Phillips automorphic scattering (Lax–Phillips 1976, *Scattering Theory for Automorphic Functions*):
  - Ambient Hilbert space $H = L^2_{\text{aut}}$ (automorphic wave equation / unitary evolution $U(t)$ on energy-renormalized or cuspidal-orthogonal automorphic data with incoming/outgoing subspaces $D_-, D_+$).
  - Orthogonal projection $\Pi_{\mathcal{K}} = P_{\mathcal{K}}$ onto $\mathcal{K} = H \ominus (D_+ \oplus D_-)$ (`L = 1`-Lipschitz idempotent retraction!).
  - **Projected semigroup** $Z(t) := P_{\mathcal{K}} U(t) P_{\mathcal{K}}$ ($t \ge 0$) — literally `PO-000`'s projected family $S_t = \Pi \circ T_t|_{\mathcal{M}}$ (which in Lax–Phillips IS a genuine $C_0$ contraction semigroup because $D_\pm$ are outgoing/incoming!).
- **Check EVERY detail rigorously:**
  1. Verify carefully the **inner product / energy form** on Lax–Phillips automorphic wave data! (CRITICAL TRAP: on $\mathrm{SL}_2(\mathbb{Z})\backslash\mathbb{H}$, the constant function gives a $1$-dimensional negative energy mode $\lambda = 0 < 1/4$ for $\Delta - \frac{1}{4}$; show explicitly how projecting out the finite-dimensional residual spectrum $\mathbb{C}\cdot 1$ makes the Lax–Phillips energy form **strictly positive-definite** on the orthogonal complement $H_0$ — and check if there are any exceptional Maass eigenvalues $0 < \lambda_j < 1/4$ for $\Gamma_0(q)$!)
  2. Verify the exact spectrum of $Z(t)$: show explicitly that every nontrivial strip zero $\rho = \beta + i\gamma \in (0, 1) + i\mathbb{R}$ produces a scattering pole at $s_0 = \rho/2$ AND a genuine **in-domain nonzero eigenvector** $v_\rho \in \mathcal{K}$ of $Z(t)$ with eigenvalue
     $$Z(t) v_\rho = e^{t(\rho - 1)/2} v_\rho \quad \text{(CHECK exact sign and factor of } 1/2\text{!)}.$$
  3. Notice that **BOTH** $\rho = \tfrac{1}{2} + a + i\gamma$ AND $1 - \bar\rho = \tfrac{1}{2} - a + i\gamma$ satisfy $\Re(\rho - 1)/2 < 0$ and $\Re((1-\bar\rho) - 1)/2 < 0$, so **BOTH live strictly inside the finite-norm positive-definite Hilbert space $\mathcal{K}$** AND satisfy $|e^{t(\rho-1)/2}| < 1$!
  4. **Now run the GRH Decisive Test:**
     - What does the contraction bound $\|Z(t)\| \le 1$ actually force? Only $\Re\rho \le 1$ (NOT $\Re\rho = \tfrac{1}{2}$!).
     - What does the **rescaled operator** $e^{t/4} Z(t)$ do? Under RH, its spectral radius is $r(e^{t/4} Z(t)) = 1$, AND its eigenvalues sit on the unit circle $|e^{t(\rho - 1/2)/2}| = 1$! **Test whether $e^{t/4} Z(t)$ is a contraction (or power-bounded) unconditionally, OR exhibit the exact symbolic obstruction separating $\|Z(t)\| \le 1$ (unconditional) from $r(Z(t)) \le e^{-t/4}$ (equivalent to RH/GRH)!**

### Construction 2 — Finite-Dimensional Automorphic Lattice / `grh-projection` PO-000 Audit
Briefly test whether a finite-dimensional Hermitian lattice / Gram-matrix carrier (like `D.rows` in `grh-compact` / `grh-projection`) can be cast as a `PO-000` carrier $(X, \|\cdot\|, U, \Pi)$, explicitly respecting the three kernel-checked obstructions already in `experiments/riemann_hypo/docs/grh-projection/`:
- `QuotientShear` $5^{n+1}$ (full Gram determinant $= 1$ while visible minor & Schur quotient have unbounded $5$-adic valuation),
- `IsSpread` hyperplane saturation ($\eta \ge 1/(2d)$ allows rank $d - 1 < d$),
- `1/1025` shear projector coverage gap.

---

## Required Output Format & Strict Claim Hygiene

- Be 100% explicit and exact with every sign, norm, residual-spectrum subtraction, complex character $\chi \neq \bar\chi$, principal $\chi_0$ ($q \ge 1$), and imprimitive deflation.
- Explicitly check all four criteria: (H1) genuine automorphic construction, (H2) exact `PO-000` axioms (`‖Z(t)‖ ≤ 1`, `P_K` Lipschitz, `htrivial`), (H3) **both** $\rho$ and $1-\bar\rho$ strictly in-domain with finite positive norm, and (H4) whether GRH follows or which exact symbolic inequality decouples (H1–H3) from GRH.
- Include concrete exact rational / finite-dimensional checkable equations so we can mechanically verify every algebraic step in Python (`fractions.Fraction`) and Core Lean `v4.33.0`.
- Zero hype verbs, zero circularity, zero unverified claims.
