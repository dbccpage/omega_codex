# [TFQ-2643] Smolin 2015: maximal variety and the quantum potential

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `SOURCE_RECORD` (this page); claim nodes `VAR-*` carry their own statuses
> **DAG nodes**: `VAR-SMOLIN-2015-SOURCE` and the nodes listed in section 4
> **Parent record**: `TFQ-0085` (reading order only)

**AuthorityEffect:** None. This page records an external paper, checks its continuum identities exactly, and lists each admission its large-N limit makes. Nothing in the paper is used as a premise of any result of this repository.

Status: AI-drafted, awaiting human review.

Source: L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938 v1 (9 June 2015); doi:10.1007/s10701-016-9994-x. Equation numbers below are the arXiv version's; the text was read from an extraction that garbles some exponents (eqs. 30, 32, 57–62).

Tags as in [TFQ-2639](tfq_2639_variety_barbour_smolin_1992.md).

## 1. The claim

Take N identical systems with configurations x_k ∈ R^d. The view of i from k is V_i^k = (x_i − x_k)/D(i,k)², with D cut off beyond a distance R (eqs. 6–7); the distinctiveness of i and j is I_ij = (1/N) Σ_k |V_i^k − V_j^k|² (eq. 8); the variety is V = (A/N²) Σ_{i≠j} I_ij (eq. 9). The potential energy is posited to be U_V = −(ħ²/8m) V (eq. 10). As N → ∞ the variety becomes

U_V = (ħ²/8m) ∫ dᵈz ρ (∇ρ/ρ)² + O(N^{−2/d})   (eq. 31),

whose variation is Bohm's quantum potential Q = −(ħ²/2m) ∇²√ρ/√ρ (eq. 52). With Ψ = √ρ e^{iS/ħ}, the continuity equation and the Hamilton–Jacobi equation with Q are the imaginary and real parts of the Schrödinger equation (eqs. 50–54). **Supplied.**

## 2. Where it meets the classical-action paper

The exact residual identity of [TFQ-2622](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md) says that √ρ e^{iφ/ħ} built from the classical Hamilton–Jacobi and continuity equations misses the Schrödinger equation by exactly −Q√ρ times the phase. **Witnessed** (Lean, `CAW-SCHRODINGER-RESIDUAL-IDENTITY`). Smolin's large-N variety supplies exactly that term, with the right coefficient: the Euler–Lagrange derivative of (ħ²/8m)(∇ρ)²/ρ is Q, in one, two and three dimensions. **Witnessed** (exact SymPy, `VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL`). So the two papers sit on one identity. Lohmiller and Slotine make Q vanish by assuming ∇²√ρ = 0 on each branch; Smolin obtains Q as the limit of a finite sum. **Derived.**

## 3. The price of the limit

The finite variety of eq. 9 is exact for each N: with rational positions it is a fraction (after the cutoff, a rational function of the coordinates). Every step to eq. 31 is an admission, and none comes with an error bound:

| Step | Admission | Equation | Status |
|---|---|---|---|
| S1 | configurations in R^d, not a finite set | Sec. 2 | Supplied |
| S2 | sums over N systems become integrals against a density ρ as N → ∞ | 22 | OPEN |
| S3 | ρ exists and is smooth on the scale a (second-order Taylor expansion) | 28 | OPEN |
| S4 | short-distance cutoff a = (Nρ)^{−1/d} from nearest-neighbour spacing | 24–25 | Supplied |
| S5 | N → ∞ with r′ = N^{1/d} R fixed | 26 | OPEN |
| S6 | total derivatives and O(N^{−2/d}) dropped | 30–31 | OPEN |
| S7 | adjustable normalisations Z, Z_V, Z_KE, Z_0 | 23, 29, 38, 47 | Supplied |
| S8 | A and ħ inserted so the prefactor is ħ²/8m | 10, 16 | Supplied |
| S9a | a continuous phase w(x) interpolating the N phases | 33 | Supplied |
| S9b | S defined only modulo 2πħ; a branch of S = −iħ log w chosen on each region | 16 | OPEN |
| S9c | U(1) winding: the phase change around every closed loop is an integer multiple of 2πħ (the Takabayashi–Wallstrom condition, Sec. 2.1), not imposed by the hydrodynamic equations | 13–17 | OPEN |
| S9d | p = ∇S needs S differentiable; points where ρ = 0 are excluded and the exclusion stated | 13 | OPEN |
| S10 | one subsystem's density converges to the ensemble density; "has not been shown" | 55 | OPEN |

Eqs. 31–32 do state an asymptotic rate, corrections of order N^{−2/d}; what is missing is a certified finite-N bound with its constants and conditions. In CODA terms, S2–S6 are a CS_Q bridge with no declared error budget, so by the QM-001-C11 fence the continuum claim terminalizes as OracleNeeded(Convergence). **Derived.**

The quantity to certify is the renormalized potential energy, not the raw variety. By eq. 30 the raw variety is a constant 1/R² term *minus* the Fisher term plus corrections; the Fisher term enters with a positive sign only in U_V = −(ħ²/8m)V (eqs. 10, 31), after the constant is removed. A certificate would bound

|−(ħ²/8m)(Z_V(N)·V_N − C_R) − (ħ²/8m)∫(∇ρ)²/ρ|

for each N, with every ingredient declared: the normalization Z_V(N) (eq. 29), the subtracted constant C_R, the map from configurations to ρ (S4), the cutoff scaling r′ (S5), and the boundary and support hypotheses under which total derivatives are dropped (S6). Revised 2026-11-11 after review: an earlier version compared V_N with the Fisher term directly, which has the wrong sign and ignores the constant.

## 4. Claim nodes

| Node | Paper | Verdict | Tag |
|---|---|---|---|
| `VAR-SMOLIN-2015-SOURCE` | whole paper | source record | Supplied |
| `VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL` | eqs. 31, 49–54 | the variation of the Fisher term is Q; the coefficients 1/8 and 1/2 agree; Q is exactly the term the classical-action wave drops | Witnessed (exact SymPy) |
| `VAR-SMOLIN-LARGE-N-ADMISSIONS` | eqs. 22–47, 55 | S1–S10 above; no error bound | OPEN |
| `VAR-SMOLIN-BORN-BY-IDENTIFICATION` | eqs. 22, 53 | \|Ψ\|² = ρ by construction; the Born rule is not derived | Supplied |
| `VAR-SMOLIN-FINITE-N-DEPARTURES` | eqs. 6, 12, 32, 56–62, Sec. 4 | N = 1 classical, N = 2 no Q (the eq. 12 sum over distinct indices is empty), N ≥ 3 Q enters (eq. 56); corrections of order N^{−2/d} with a free parameter; N = 2 and N = 3 are finite fixtures | OPEN |

## 5. Evidence

- `dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py`: exact SymPy, imports no repository code.
