# Attempt P1 (`fugu-ultra-v2.0`, `xhigh`): Prime / Euler-Product / Gaussian-Weighted / Adelic-Semilocal Arithmetic Carrier for `PO-000`

## Exact Task

**Exhibit a concrete arithmetic carrier $(X_\chi, \|\cdot\|_\chi, U_\chi, \Pi_\chi)$ constructed solely from prime/automorphic data — not assumed — where `PO-000`'s hypotheses hold and `htrivial` does not place off-line zeros outside the norm domain (the same gap isolated in `grh-fugu-attempt2` and `grh-projection`).**

Work across every Dirichlet character $\chi \bmod q$ (explicitly covering modulus $1$ / $\zeta(s)$, complex characters $\chi \neq \bar\chi$, principal $\chi_0$, and primitive-to-imprimitive deflation on $\Re s > 0$).

---

## Exact Formal Hypotheses of `PO-000` (`atlas/papers/003_projection_obstruction/010_projection_obstruction`)

Your concrete arithmetic construction $(X_\chi, \|\cdot\|_\chi, U_\chi, \Pi_\chi)$ must be checked explicitly against **every** formal hypothesis of `PO-000`:

1. **Normed/Banach/Hilbert Carrier `(X_χ, ‖·‖_χ)` (`§2.1`, `po000_l001_projection_transfer.lean`):**
   - A genuine seminormed/normed space $(X_\chi, \|\cdot\|_\chi)$ constructed strictly from prime/arithmetic data (NOT assumed to exist, NOT an indefinite Krein form disguised as a norm).
2. **Contraction/Unitary Evolution `U_χ` and Retraction `Π_χ` (`§2.2`, `§3.1`, `po000_l001_projection_transfer.lean`):**
   - A concrete $C_0$ contraction (or unitary) semigroup $\{U_\chi(u)\}_{u \ge 0}$ on $X_\chi$ (`‖U_χ(u) x‖_χ ≤ ‖x‖_χ`) and a concrete retraction $\Pi_\chi : X_\chi \to \mathcal{M}_\chi$ ($\Pi_\chi \circ \Pi_\chi = \Pi_\chi$) that is $L$-Lipschitz (`‖Π_χ x - Π_χ y‖_χ ≤ L ‖x - y‖_χ`) so `transfer_of_lipschitz` (`C Π_χ x ≥ C Π_χ y - (1 + L) ‖x - y‖_χ`, where `C Π_χ x := ‖x - Π_χ x‖_χ`) holds unconditionally.
3. **Observer Visibility & `htrivial` (`§7.4`, `po000_l004_observer_visibility.lean`):**
   - A concrete observer carrier: index set $E$, seminormed fibers $F_e$, observers $a \in A$ watching $E^a \subseteq E$, contractive maps `obs a e : F_e → V_{a,e}` (`‖obs a e v‖ ≤ ‖v‖`), raw defect `rawNorm Δ = ∑_e ‖Δ_e‖`, local tallies `tally a Δ = ∑_{e ∈ E^a} ‖obs a e (Δ_e)‖`, `AllGreen Δ ↔ ∀ a, tally a Δ = 0`, and **`htrivial`**:
     $$\forall e,\ \forall v \in F_e,\quad (\forall a,\ e \in E^a \to \operatorname{obs}_{a,e}(v) = 0) \implies v = 0,$$
     which by Corollary 7.4.7 (`rawNorm_eq_zero_of_allGreen`) forces `AllGreen Δ → rawNorm Δ = 0`.
4. **No Domain Exile (The Exact Gap from `grh-fugu-attempt2` and `grh-projection`):**
   - Every nontrivial strip zero $\rho \in (0, 1) + i\mathbb{R}$ of $L(s, \chi^*)$ — **BOTH $\rho = \tfrac{1}{2} + a + i\gamma$ AND its reflected partner $1 - \bar\rho = \tfrac{1}{2} - a + i\gamma$** — MUST map to a genuine **in-domain, finite-norm, nonzero** element inside $X_\chi$ (NOT $\infty$-norm outside unweighted $L^2(\mathbb{R}_+, dx/x)$, NOT exiled to a half-line like $1 - \bar\rho \notin L^2(0,1]$ in twisted Beurling–Nyman, NOT a non-$L^2$ resonance like $E(\cdot, \rho/2)$ in Maass–Selberg, and NOT annihilated by the observation map).

---

## Route Focus for Attempt P1 (Prime / Euler-Product / Gaussian-Weighted / Adelic-Semilocal Carriers)

Do NOT repeat failed constructions from Attempts 1 & 2 (`grh-fugu-attempt1` / `grh-fugu-attempt2`):
- Skip unweighted $L^2(\mathbb{R}_+, dx/x)$, indefinite Weil pairing $Q_\chi(g)$, raw Maass–Selberg $E^T(\cdot, \rho/2)$, and plain $L^2(0,1]$ Beurling–Nyman where $1 - \bar\rho$ drops out.
- Instead, test **genuine prime/analytic carriers where BOTH $\rho$ and $1-\bar\rho$ CAN stay in-domain**, for example:
  1. **Exponentially-Weighted / Gaussian-Smoothed Shift-and-Retraction Carrier on $D_\chi(u)$** (e.g., $X_\chi = L^2(\mathbb{R}, e^{-2c|u|} du)$ or $L^2(\mathbb{R}, e^{-2\sigma u} du)$ with $c > \tfrac{1}{2}$, where BOTH $e^{u(\rho-1/2)}$ and $e^{u(1-\bar\rho-1/2)}$ have finite norm for every strip zero $\rho \in (0,1)+i\mathbb{R}$, paired with explicit prime shift $U_\chi(u)$, critical-line retraction $\Pi_\chi$, and contractive Fourier/Laplace observers satisfying `htrivial`!).
  2. **Hardy/Bergman / Disk-Transfer Carrier** built from Attempt 1A's Möbius transfer germ $F_{\chi,x}(z) = s_x'(z)(\xi'_{\chi^*}/\xi_{\chi^*})(s_x(z))$ or an **Euler-Factor Product Retraction** $\Pi_S(\rho) = \bigotimes_{p \in S} \rho_p$ on a semilocal/adelic prime-indexed carrier (explicitly mirroring `PO-000`'s literal product-of-marginals retraction $\Pi(\rho) = \bigotimes_v \operatorname{Tr}_{V\setminus\{v\}}(\rho)$!).

---

## Mandatory Four-Point Verification & Honesty Gate

For your **best concrete arithmetic carrier** $(X_\chi, \|\cdot\|_\chi, U_\chi, \Pi_\chi)$:
1. **Construct EVERY component explicitly** from prime/arithmetic data (space, norm, semigroup $U_\chi$, retraction $\Pi_\chi$, Lipschitz constant $L$, observer family $(E, F, V, \operatorname{obs})$, and explicit in-domain vectors $v_{\chi,\rho}, v_{\chi,1-\bar\rho} \in X_\chi$ with exact finite norms!).
2. **Verify each `PO-000` hypothesis line-by-line:**
   - Does `‖U_χ(u)‖ ≤ 1` hold unconditionally? (Check carefully: if you weight by $e^{-2c|u|}$ with $c > 1/2$, does the shift $U_\chi(u)$ stay a contraction, or does $\|U_\chi(u)\| = e^{c|u|}$? If you rescale $e^{-cu} U_\chi(u)$ to restore contractivity `‖e^{-cu} U_χ(u)‖ ≤ 1`, what happens to the eigenvalues of $\rho$ and $1-\bar\rho$?)
   - Does $\Pi_\chi \circ \Pi_\chi = \Pi_\chi$ and $L$-Lipschitz `transfer_of_lipschitz` hold unconditionally?
   - Does `htrivial` hold unconditionally WITHOUT sending off-line zeros outside the norm domain?
3. **Run the GRH Decisive Test (No Circularity!):**
   - Once `(H1)` arithmetic construction, `(H2)` PO-000 hypotheses (`‖U_χ‖ ≤ 1`, `Π_χ` Lipschitz, `htrivial`), and `(H3)` BOTH $\rho, 1-\bar\rho \in X_\chi \setminus \{0\}$ all hold: **does `AllGreen` or `‖U_χ‖ ≤ 1` force $\Re\rho = \tfrac{1}{2}$?**
   - If YES: give the complete non-circular proof covering complex $\chi$, principal $\chi_0$ ($q \ge 1$), and imprimitive deflation.
   - If NO: prove the **exact unconditional Carrier Existence + Decoupling Theorem** — showing explicitly that $(X_\chi, \|\cdot\|_\chi, U_\chi, \Pi_\chi)$ **DOES** satisfy `PO-000`'s axioms AND keeps both $\rho, 1-\bar\rho$ strictly in-domain with `htrivial`, AND exhibiting the **exact symbolic line** where an off-line pair STILL survives (e.g., rescaled contraction disk $|e^{u(\rho - 1/2 - c)}| = e^{u(\Re\rho - 1/2 - c)} < 1$ for both $\rho$ and $1-\bar\rho$ whenever $c \ge 1/2$, OR `AllGreen` on the arithmetic defect being equivalent to $D_\chi(u) = O(1)$ / GRH!).
4. **Provide exact rational/finite test witnesses** (concrete numbers or finite-rank checkable equations) so we can mechanically verify every single theorem and counterexample in Python (`fractions.Fraction` / `mpmath`) and Core Lean `v4.33.0`.

Keep zero hype verbs, zero circularity, and complete rigor on complex characters, modulus 1, and imprimitive deflation.
