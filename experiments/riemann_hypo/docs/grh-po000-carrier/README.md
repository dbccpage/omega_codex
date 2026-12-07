# Arithmetic Carriers for `PO-000` (`010_projection_obstruction`) and Dirichlet GRH

**AuthorityEffect:** None.

**Statement** Across three Fugu attempts (`P1`, `P2`, `P3`), we construct a concrete, genuinely arithmetic-coupled, all-parity ($\kappa \in \{0, 1\}$), pure-Eisenstein Lax–Phillips / Sz.-Nagy–Foias carrier $(\widehat{\mathcal{H}}_{\psi,\mathrm{Eis}}, \mathcal{K}_\psi, \mathcal{U}_\psi(t), P_{\mathcal{K}_\psi}, Z_\psi(t))$ from automorphic data on $\Gamma_0(f)\backslash\mathbb{H}$ that satisfies `PO-000`'s contraction, $L=1$-Lipschitz retraction, metric separation (`htrivial`), and no-domain-exile requirements (placing **both** $\rho$ and $1-\bar\rho$ inside the positive-definite Hilbert space $\mathcal{K}_\psi$ as intrinsic nonzero reproducing-kernel eigenvectors $k_{(1-\bar\rho)/2}, k_{\rho/2}$). We then establish unconditionally — via Sarason commutant lifting, Riemann–von Mangoldt zero counting, and Montel/Rouché — that $\|Z_\psi(t)\| = r(Z_\psi(t)) = 1$ and $\inf_{\|x\|=1}\|(I - P_{\mathcal{K}_\psi})\mathcal{U}_\psi(t)x\|^2 = 0$ for every $t > 0$, even if GRH holds.

**Holds On (Terms)** Essential self-adjointness of weight-$\kappa$ ($\kappa \in \{0,1\}$) hyperbolic Laplacians $\Delta_\kappa = -y^2(\partial_x^2 + \partial_y^2) + i\kappa y\partial_x$ on $\Gamma_0(f)\backslash\mathbb{H}$, Eisenstein spectral decomposition removing all cuspidal and residual point spectrum ($\mathcal{H}_{\psi,\mathrm{Eis}} = (\mathcal{H}_{\psi,\mathrm{cusp}} \oplus \mathcal{H}_{\psi,\mathrm{res}})^\perp$), residual Blaschke reduction $\widetilde{\phi}(s) = \frac{s-1}{s}\phi(s) = \frac{\xi(2s-1)}{\xi(2s)}$ at $f=1$, Sz.-Nagy–Foias model-space duality, Sarason's commutant lifting theorem, Riemann–von Mangoldt zero counting $N_\psi(2T) - N_\psi(T) \asymp T\log T$, Montel/Rouché, and exact integer/rational arithmetic. Builds on [PO-000](../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md), [Attempt 1](../grh-fugu-attempt1/README.md) (`14e937960e`), and [Attempt 2](../grh-fugu-attempt2/README.md) (`5208a2f508`).

**Discharges / Extends** Resolves the concrete arithmetic-carrier question left at the end of `grh-fugu-attempt2` and `grh-projection`: separates spectator hand-tagging (`P1`) from genuine spectral coupling (`P2`/`P3`), repairs four concrete errors in `P2` (cuspidal unit-circle spectrum, odd-character weight-0 collapse, norm vs. spectral radius, and misstated `grh-projection` witnesses), verifies explicit $q=1$ and $q=5$ even/odd scattering matrices to 40-digit precision, and establishes the unconditional Norm-One Theorem (`‖Z_ψ(t)‖ = r(Z_ψ(t)) = 1`) refuting the naive Lax–Phillips unweighted spectral-radius equivalence $r(Z_\psi(t)) \le e^{-t/4}$ on $\mathcal{K}_\psi$.

**Counterexamples / Excluded Scope**
- `countermodel:` Attempt `P1`'s weighted Hilbert space $H_f = L^2(\mathbb{R}, e^{-2|t|}dt)$ with $d_{\chi;j,m} = 3 \cdot 2^{-(j+m)}\chi^*(p_j)^m$ satisfies every formal `PO-000` axiom with exact rational norms ($B(1/4) = 11/315$, $\|v_{\chi,3/4}\|_\chi^2 = 326/315$, $\|v_{\chi,3/4} - v_{\chi,1/4}\|_\chi^2 = 2/15$), yet decouples the prime coefficients into a spectator unit vector and hand-tags arbitrary strip points $s$; `obstructs:` treating formal satisfaction of `PO-000` axioms as a genuinely arithmetic-coupled spectral carrier.
- `countermodel:` On full $\mathcal{K}_\chi$, Maass cusp forms supply unit-circle eigenvalues $e^{\pm i r_j t}$, and weight-$0$ $L^2(\Gamma_0(q)\backslash\mathbb{H}, \chi)$ vanishes identically whenever $\chi(-1) = -1$; `obstructs:` Attempt `P2`'s unprojected weight-$0$ carrier.
- `countermodel:` Unconditional Norm-One Theorem (`P3`, §III.4) together with the finite-block analogue $T = \bigoplus_{m\ge 1} J_m$ ($\sigma_p(T) = \{0\}$, $\|T^n\| = r(T) = 1$); `obstructs:` deriving a zero-free strip or GRH from unweighted `PO-000` Pythagorean retraction-defect lower bounds $\inf_{\|x\|=1}\|(I-P_{\mathcal{K}})\mathcal{U}(t)x\|^2 \ge \delta > 0$ or unweighted spectral radius $r(Z_\psi(t)) \le e^{-t/4}$ on the unmodified pure-Eisenstein model space $\mathcal{K}_\psi$.

**Lean / Python / Receipt Pointers**
- Core Lean `v4.33.0` (`import Init`, 9 theorems, 0 `sorry`, 0 custom axioms): [PO000ArithmeticCarrierCore.lean](PO000ArithmeticCarrierCore.lean)
- Reproducible verifier (`Fraction` + 40-digit `mpmath`, SHA-256 prompt/output custody for P1–P3): [check_po000_carrier.py](check_po000_carrier.py)
- Verification receipt: [receipts/po000_carrier_verification_receipt.json](receipts/po000_carrier_verification_receipt.json)
- Verbatim transcripts, prompts, and API receipts:
  - `P1` (`fugu-ultra-v2.0`, `xhigh`): [attempt_p1_fugu_ultra_v2.md](attempt_p1_fugu_ultra_v2.md) · [prompt](prompts/prompt_p1_fugu_ultra_v2.md) · [receipt](receipts/attempt_p1_fugu_ultra_v2_receipt.json)
  - `P2` (`fugu-max`, `high`): [attempt_p2_fugu_max.md](attempt_p2_fugu_max.md) · [prompt](prompts/prompt_p2_fugu_max.md) · [receipt](receipts/attempt_p2_fugu_max_receipt.json)
  - `P3` (`fugu-ultra-v2.0`, `xhigh`): [attempt_p3_fugu_ultra_v2.md](attempt_p3_fugu_ultra_v2.md) · [prompt](prompts/prompt_p3_fugu_ultra_v2.md) · [receipt](receipts/attempt_p3_fugu_ultra_v2_receipt.json)

---

## 1. Progression Across Attempts P1, P2, and P3

| Attempt | Model / Telemetry | Carrier Construction | What Survives | Exact Defect / Obstruction Found |
| --- | --- | --- | --- | --- |
| `P1` | `fugu-ultra-v2.0` (`xhigh`, `1138s`, `25,818` out) | $H_f = L^2(\mathbb{R}, e^{-2|t|}dt)$, $S(u)h(t) = e^{-u}h(t+u)$, $\Pi_\chi(F^0,F^\perp)=(P_\chi F^0,0)$ | Exact rational norms ($B(1/4) = 11/315$, $4\times 4$ idempotent $P$, sharp $\|S(u)\|=1$); formal `PO-000` axioms hold with both $\rho, 1-\bar\rho$ in-domain. | **Spectator shortcut:** prime data $d_{\chi;j,m}$ sit in a decoupled unit vector; $v_{\chi,s}$ hand-tags arbitrary strip points $s$ rather than extracting $Z(L(s,\chi^*))$. Also $|\mu_s(u)| = e^{(a-1)u} < 1$ admits off-line modes. |
| `P2` | `fugu-max` (`high`, `193s`, `32,956` out) | Shifted Lax–Phillips $\mathcal{K}_\chi$ on $\Gamma_0(q)\backslash\mathbb{H}$ with $Z_\chi(t) = P_\chi U_\chi(t) P_\chi$ | Genuine automorphic spectral coupling: zeros emerge intrinsically as $e^{t(\rho-1)/2}, e^{-t\bar\rho/2}$ in a positive Hilbert space. | **Four caught defects:** (1) Maass cusp forms put unit-circle eigenvalues in $\mathcal{K}_\chi$; (2) weight-0 $L^2(\Gamma_0(q)\backslash\mathbb{H},\chi) = \{0\}$ for odd $\chi(-1)=-1$; (3) non-normal norm vs. spectral radius & inverted imprimitive Euler exponent (`-1` vs. `+1`); (4) misstated `QuotientShear` and `1/1025` witnesses. |
| `P3` | `fugu-ultra-v2.0` (`xhigh`, `1162s`, `33,276` out) | All-parity ($\kappa \in \{0,1\}$) pure-Eisenstein Sz.-Nagy–Foias model space $\mathcal{K}_\psi = H^2(\mathbb{C}_+,\mathbb{C}^\nu) \ominus \Theta_\psi H^2(\mathbb{C}_+,\mathbb{C}^\nu)$ | Repairs all four `P2` defects, checks explicit $q=1$ ($\widetilde{\phi}(1) = 3/\pi$) and $q=5$ even/odd scattering matrices to 40 digits, derives exact resonant leakage rate $1 - \Re\rho$. | **Unconditional Norm-One Theorem (§III.4):** $\|Z_\psi(t)\| = r(Z_\psi(t)) = 1$ and $\inf_{\|x\|=1}\|(I-P_{\mathcal{K}_\psi})\mathcal{U}_\psi(t)x\|^2 = 0$ for all $t > 0$, even under GRH. |

---

## 2. The Repaired Arithmetic `PO-000` Carrier & Norm-One Theorem (`P3`)

For primitive $\psi = \chi^* \bmod f$ with parity $\psi(-1) = (-1)^\kappa$ ($\kappa \in \{0, 1\}$), define $\Delta_\kappa = -y^2(\partial_x^2 + \partial_y^2) + i\kappa y\partial_x$ on $\Gamma_0(f)\backslash\mathbb{H}$ (weight $0$ for even $\psi$, weight $1$ for odd $\psi$), remove all cuspidal and residual point spectrum ($\mathcal{H}_{\psi,\mathrm{Eis}} = (\mathcal{H}_{\psi,\mathrm{cusp}} \oplus \mathcal{H}_{\psi,\mathrm{res}})^\perp$), and form the completed inner characteristic function on $\mathbb{C}_+ = \{\Re w > 0\}$:
$$\Theta_\psi(w) = \begin{cases} \dfrac{\xi(2w)}{\xi(2w+1)}, & \psi = \mathbf{1}\ (f=1,\ \text{residual pole removed via }\tfrac{s-1}{s}), \\[1em] \begin{pmatrix} 0 & \theta_\psi(w) \\ \theta_{\overline\psi}(w) & 0 \end{pmatrix}, & \psi \text{ nonprincipal},\quad \theta_\psi(w) = \dfrac{\Lambda(2w,\psi)}{\Lambda(2w+1,\psi)}. \end{cases}$$

The properly typed `PO-000` carrier is $(\widehat{\mathcal{H}}_{\psi,\mathrm{Eis}}, \mathcal{K}_\psi, \mathcal{U}_\psi(t), P_{\mathcal{K}_\psi}, Z_\psi(t))$ with $\mathcal{K}_\psi = H^2(\mathbb{C}_+,\mathbb{C}^\nu) \ominus \Theta_\psi H^2(\mathbb{C}_+,\mathbb{C}^\nu)$, ambient unitary $\mathcal{U}_\psi(t)F(iy) = e^{ity}F(iy)$, orthogonal ($L=1$-Lipschitz) projection $P_{\mathcal{K}_\psi}$, and compressed semigroup $Z_\psi(t) = P_{\mathcal{K}_\psi}\mathcal{U}_\psi(t)|_{\mathcal{K}_\psi}$. Imprimitive $\chi \bmod q$ embeds via its inducing primitive block $\psi \bmod f$ with $+1$ deflation factor $\prod_{p\mid q,\, p\nmid f}(1-\psi(p)p^{-s})$.

- **Intrinsic in-domain reflected eigenvectors:** Every nontrivial zero $\rho \in (0, 1) + i\mathbb{R}$ and its reflected partner $1-\bar\rho$ give reproducing kernels $v_\rho = k_{(1-\bar\rho)/2}, v_{1-\bar\rho} = k_{\rho/2} \in \mathcal{K}_\psi \setminus \{0\}$ with
  $$Z_\psi(t)v_\rho = e^{t(\rho-1)/2}v_\rho, \qquad Z_\psi(t)v_{1-\bar\rho} = e^{-t\bar\rho/2}v_{1-\bar\rho},$$
  and exact Pythagorean retraction-defect leakage
  $$\|(I - P_{\mathcal{K}_\psi})\mathcal{U}_\psi(t) x_\rho\|^2 = 1 - e^{t(\Re\rho - 1)}, \qquad \left.\frac{d}{dt}\right|_{0^+} \|(I - P_{\mathcal{K}_\psi})\mathcal{U}_\psi(t) x_\rho\|^2 = 1 - \Re\rho.$$
- **Unconditional Norm-One Obstruction (`P3`, §III.4):** Writing $Z_\psi(t) = A_t^*$ with $A_t = P_{K_\theta} M_{e^{-tw}}|_{K_\theta}$, Sarason's commutant lifting theorem gives $\|Z_\psi(t)\| = \inf_{h \in H^\infty(\mathbb{C}_+)}\|e^{-tw} + \theta h\|_\infty$. If $\|A_t\| < 1$, an interpolant $F \in H^\infty(\mathbb{C}_+)$ with $\|F\|_\infty \le c < 1$ satisfies $F(\lambda) = e^{-t\lambda}$ at every zero $\lambda = \rho/2$. By Riemann–von Mangoldt ($N_\psi(2T) - N_\psi(T) \asymp T\log T$) and reflection symmetry, vertical strips of unit height in $[\tfrac{1}{4}, \tfrac{1}{2}) + i\mathbb{R}$ contain $N_j \to \infty$ zeros; shifting $F_j(w) = e^{itY_j} F(w + iY_j)$ and applying Montel + Rouché forces $F_\infty(w) \equiv e^{-tw}$, contradicting $\sup_{\Re w > 0}|e^{-tw}| = 1 > c$. Hence $\|Z_\psi(t)\| = 1$ for all $t > 0$, Gelfand's formula gives $r(Z_\psi(t)) = \lim_{n\to\infty}\|Z_\psi(nt)\|^{1/n} = 1$, and
  $$\inf_{x \in \mathcal{K}_\psi,\ \|x\|=1}\|(I - P_{\mathcal{K}_\psi})\mathcal{U}_\psi(t) x\|^2 = 1 - \|Z_\psi(t)\|^2 = 0 \qquad (\forall t > 0),$$
  even under GRH.

---

## 3. Claim Hygiene & Reproduction

1. **What this artifact supports:** Explicit construction of the all-parity pure-Eisenstein Lax–Phillips `PO-000` carrier with both $\rho$ and $1-\bar\rho$ strictly in-domain, the unconditional Norm-One Theorem ($\|Z_\psi(t)\| = r(Z_\psi(t)) = 1$ for all $t > 0$), exact rational and 40-digit `mpmath` checks (`tilde_phi(1) - 3/pi = 1.15e-41`, `R_{chi_5}(1/2)` diff `2.01e-41`, `R_{chi_2}(1/2) = 1` diff `3.13e-13`), 9 Core Lean `v4.33.0` algebraic theorems (`0` `sorry`, `0` custom axioms), and SHA-256 prompt/transcript custody for `P1`–`P3`.
2. **What it does not support:** Any proof of RH or Dirichlet GRH, any uniform zero-free strip from unweighted `PO-000` retraction-defect bounds, or any claim that high-frequency-damped resolvent criteria (such as $Z_\psi(t)(B - \mu)^{-N}$ on smooth domains) are refuted by the unweighted Norm-One Theorem.
3. **Narrowest defensible claim:** An intrinsically arithmetic-coupled positive-definite `PO-000` carrier keeping both reflected zeros in-domain exists unconditionally for every Dirichlet character, but high-frequency vertical zero accumulation ($N_\psi(2T)-N_\psi(T) \asymp T\log T$) forces $\|Z_\psi(t)\| = r(Z_\psi(t)) = 1$ on the unweighted model space even under GRH, so unweighted `PO-000` retraction-defect lower bounds cannot isolate off-line zeros.
4. **Next test needed (stopping here per instruction):** Any future spectral carrier approach would have to replace the unweighted norm on $\mathcal{K}_\psi$ with a frequency-damped domain norm (e.g., resolvent-weighted $Z_\psi(t)(B - \mu)^{-N}$) while showing that the damping preserves genuine arithmetic control over off-line real parts rather than trading it for a weighted-shift contraction disk.

Reproduce from the repository root:

```sh
python -O -B experiments/riemann_hypo/docs/grh-po000-carrier/check_po000_carrier.py
elan run leanprover/lean4:v4.33.0 lean experiments/riemann_hypo/docs/grh-po000-carrier/PO000ArithmeticCarrierCore.lean
```
