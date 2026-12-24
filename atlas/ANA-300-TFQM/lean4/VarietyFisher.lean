import ClassicalActionWave

/-!
# Smolin's Fisher term gives Bohm's quantum potential

AuthorityEffect: None.

Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938, obtains in
the large-N limit the term `U = (ħ²/8m) ∫ (∇ρ)²/ρ` (eq. 31) and states that its variation is
Bohm's quantum potential `Q = −(ħ²/2m) ∇²√ρ / √ρ` (eq. 52). The record TFQ-2643 read the arXiv
version v1 (9 June 2015); in it the Fisher coefficient is `k = ħ²/8m`.

This module ports the exact SymPy check `checks/independent/var-fisher-variation-is-bohm-potential.py`
to Lean core, in a commutative ring with derivations (the setting of `ClassicalActionWave`).
`√ρ`, `1/ρ` and `exp(iS/ħ)` enter only as ring elements `a`, `ρi`, `E` with supplied laws
`a * a = ρ`, `ρ * ρi = 1`, `D E = (i/ħ) (D S) E`. The large-N limit is not touched.

Scope. ok1 of the SymPy check (Fisher Euler–Lagrange expression = Q) is proved for d = 1, 2, 3.
ok2 and ok3 (the wave residual) are proved for d = 1 and d = 3 only, and as implications from the
Hamilton–Jacobi-with-Q and continuity hypotheses (ok2) or from the classical equations (ok3), not as
hypothesis-free identities. `a * ai = 1` means ρ is nowhere zero, so nodal states are not covered.
-/

namespace VarietyFisher

open ClassicalActionWave

variable {R : Type} [Lean.Grind.CommRing R]

/-- A derivation kills `1`. -/
theorem derivation_one (D : Derivation R) : D 1 = 0 := by
  have h := D.map_mul 1 1
  have h1 : (1 : R) * 1 = 1 := by grind
  rw [h1] at h
  grind

/-- A derivation kills `2`. -/
theorem derivation_two (D : Derivation R) : D 2 = 0 := by
  have h := D.map_add 1 1
  have h1 : (1 : R) + 1 = 2 := by grind
  rw [h1, derivation_one] at h
  grind

/-- Derivative of an inverse: if `a * ai = 1` then `D ai = −(ai * ai) * D a`. -/
theorem derivation_inv (D : Derivation R) (a ai : R) (h : a * ai = 1) :
    D ai = -(ai * ai) * D a := by
  have h1 := D.map_mul a ai
  rw [h, derivation_one] at h1
  grind

/-- The Euler–Lagrange expression, in one direction `D`, of the density `k (Dρ)² / ρ` with
`ρ⁻¹` written as `ρi` (`ρ * ρi = 1`): `∂L/∂ρ − D(∂L/∂(Dρ)) = −k (Dρ)² ρi² − D(2 k Dρ ρi)`.
Source: Smolin 2015, arXiv:1506.02938, eq. 31 (the Fisher term `(ħ²/8m) ∫ ρ (∇ρ/ρ)²`) and
eq. 52 (its variation is `Q = −(ħ²/2m) ∇²√ρ/√ρ`); the TFQ-2643 record read v1 of the arXiv
paper, where `k = ħ²/8m`. The expression is the formal one; it is not derived from a functional
derivative here (admission F-EL). -/
def fisherEL (D : Derivation R) (k ρ ρi : R) : R :=
  -(k * (D ρ * D ρ) * (ρi * ρi)) - D (2 * k * D ρ * ρi)

/-- One dimension: with `ρ = a * a`, `a * ai = 1`, `ρi = ai * ai` and `k` constant,
`fisherEL = −4 k · D(D a) · ai`. With `k = ħ²/8m` this is `−(ħ²/2m) (Δa)/a = Q`. -/
theorem fisher_el_eq_q (D : Derivation R) (k a ai : R) (ha : a * ai = 1) (hk : D k = 0) :
    fisherEL D k (a * a) (ai * ai) = -4 * k * D (D a) * ai := by
  have hai := derivation_inv D a ai ha
  have h2 := derivation_two D
  simp only [fisherEL, Derivation.map_add, Derivation.map_mul, hai, hk, h2]
  grind

/-- Two dimensions: the sum of the per-direction expressions. Source: Smolin 2015, arXiv:1506.02938v1,
eq. 31, the density `(ħ²/8m) Σ_a (∂_a ρ)²/ρ` summed over `a = 1..d` (here `d = 2`). -/
def fisherEL2 (Dx Dy : Derivation R) (k ρ ρi : R) : R :=
  fisherEL Dx k ρ ρi + fisherEL Dy k ρ ρi

/-- Three dimensions: the sum of the per-direction expressions. Source: Smolin 2015, arXiv:1506.02938v1,
eq. 31, summed over `a = 1..d` (here `d = 3`). -/
def fisherEL3 (Dx Dy Dz : Derivation R) (k ρ ρi : R) : R :=
  fisherEL Dx k ρ ρi + fisherEL Dy k ρ ρi + fisherEL Dz k ρ ρi

/-- Two dimensions: `fisherEL2 = −4 k (Δa) ai`, `Δ = DxDx + DyDy`. -/
theorem fisher_el_eq_q2 (Dx Dy : Derivation R) (k a ai : R) (ha : a * ai = 1)
    (hkx : Dx k = 0) (hky : Dy k = 0) :
    fisherEL2 Dx Dy k (a * a) (ai * ai) = -4 * k * (Dx (Dx a) + Dy (Dy a)) * ai := by
  have hx := fisher_el_eq_q Dx k a ai ha hkx
  have hy := fisher_el_eq_q Dy k a ai ha hky
  simp only [fisherEL2, hx, hy]
  grind

/-- Three dimensions: `fisherEL3 = −4 k (Δa) ai`, `Δ = DxDx + DyDy + DzDz`. -/
theorem fisher_el_eq_q3 (Dx Dy Dz : Derivation R) (k a ai : R) (ha : a * ai = 1)
    (hkx : Dx k = 0) (hky : Dy k = 0) (hkz : Dz k = 0) :
    fisherEL3 Dx Dy Dz k (a * a) (ai * ai)
      = -4 * k * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * ai := by
  have hx := fisher_el_eq_q Dx k a ai ha hkx
  have hy := fisher_el_eq_q Dy k a ai ha hky
  have hz := fisher_el_eq_q Dz k a ai ha hkz
  simp only [fisherEL3, hx, hy, hz]
  grind

/-- One dimension, with the Q term. `Q = fisherEL` when `8 k = ħ²/m` (`hk8 : 8 * k = h * h * mi`).
If the doubled Hamilton–Jacobi residual plus `2Q` vanishes and continuity holds, the doubled
Schrödinger residual of `a * E` is `0`. Uses `ClassicalActionWave.residual_identity`. -/
theorem wave_exact_with_q (Dt Dx : Derivation R) (I h hi mi k V a ai φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (ha : a * ai = 1) (hk : Dx k = 0) (hk8 : 8 * k = h * h * mi)
    (hHJ : hamiltonJacobiResidual Dt Dx mi V φ + 2 * fisherEL Dx k (a * a) (ai * ai) = 0)
    (hC : continuityResidual Dt Dx mi a φ = 0) :
    schrodingerResidual Dt Dx I h mi V (a * E) = 0 := by
  have key := residual_identity Dt Dx I h hi mi V a φ E hI hh hIx hhix hEt hEx
  rw [fisher_el_eq_q Dx k a ai ha hk] at hHJ
  have hH : hamiltonJacobiResidual Dt Dx mi V φ = 8 * k * Dx (Dx a) * ai := by grind
  rw [hH, hC] at key
  have h0 : a * schrodingerResidual Dt Dx I h mi V (a * E) = 0 := by
    rw [key, ← hk8]; grind
  have h2 : schrodingerResidual Dt Dx I h mi V (a * E)
      = ai * (a * schrodingerResidual Dt Dx I h mi V (a * E)) := by grind
  rw [h2, h0]; grind

/-- Three dimensions, with the Q term. -/
theorem wave_exact_with_q3 (Dt Dx Dy Dz : Derivation R) (I h hi mi k V a ai φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1)
    (hIx : Dx I = 0) (hIy : Dy I = 0) (hIz : Dz I = 0)
    (hhix : Dx hi = 0) (hhiy : Dy hi = 0) (hhiz : Dz hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hEy : Dy E = I * hi * Dy φ * E) (hEz : Dz E = I * hi * Dz φ * E)
    (ha : a * ai = 1) (hkx : Dx k = 0) (hky : Dy k = 0) (hkz : Dz k = 0)
    (hk8 : 8 * k = h * h * mi)
    (hHJ : hamiltonJacobiResidual3 Dt Dx Dy Dz mi V φ
            + 2 * fisherEL3 Dx Dy Dz k (a * a) (ai * ai) = 0)
    (hC : continuityResidual3 Dt Dx Dy Dz mi a φ = 0) :
    schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E) = 0 := by
  have key := residual_identity3 Dt Dx Dy Dz I h hi mi V a φ E hI hh hIx hIy hIz
    hhix hhiy hhiz hEt hEx hEy hEz
  rw [fisher_el_eq_q3 Dx Dy Dz k a ai ha hkx hky hkz] at hHJ
  have hH : hamiltonJacobiResidual3 Dt Dx Dy Dz mi V φ
      = 8 * k * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * ai := by grind
  rw [hH, hC] at key
  have h0 : a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E) = 0 := by
    rw [key, ← hk8]; grind
  have h2 : schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
      = ai * (a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)) := by grind
  rw [h2, h0]; grind

/-- Without Q (classical Hamilton–Jacobi and continuity), one dimension: the doubled
Schrödinger residual of `a * E` is `−2 Q a E`, with `Q = fisherEL`. This is the doubled form of
the SymPy ok3, `residual / phase = −Q a` (the residual in the script is undoubled). It agrees
with `ClassicalActionWave.residual_under_classical_equations`, whose right side
`ħ² m⁻¹ a (Δa) E` equals `−2 a (Q a) E` when `8k = ħ²/m` (`Q a = −4k Δa`). -/
theorem residual_is_minus_q (Dt Dx : Derivation R) (I h hi mi k V a ai φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (ha : a * ai = 1) (hk : Dx k = 0) (hk8 : 8 * k = h * h * mi)
    (hHJ : hamiltonJacobiResidual Dt Dx mi V φ = 0)
    (hC : continuityResidual Dt Dx mi a φ = 0) :
    schrodingerResidual Dt Dx I h mi V (a * E)
      = -2 * fisherEL Dx k (a * a) (ai * ai) * (a * E) := by
  have key := residual_under_classical_equations Dt Dx I h hi mi V a φ E hI hh hIx hhix
    hEt hEx hHJ hC
  rw [fisher_el_eq_q Dx k a ai ha hk]
  have h0 : a * schrodingerResidual Dt Dx I h mi V (a * E)
      = a * (-2 * (-4 * k * Dx (Dx a) * ai) * (a * E)) := by
    rw [key, ← hk8]; grind
  have h2 : schrodingerResidual Dt Dx I h mi V (a * E)
      = ai * (a * schrodingerResidual Dt Dx I h mi V (a * E)) := by grind
  rw [h2, h0]; grind

/-- Three-dimensional form of `residual_is_minus_q`. -/
theorem residual_is_minus_q3 (Dt Dx Dy Dz : Derivation R) (I h hi mi k V a ai φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1)
    (hIx : Dx I = 0) (hIy : Dy I = 0) (hIz : Dz I = 0)
    (hhix : Dx hi = 0) (hhiy : Dy hi = 0) (hhiz : Dz hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (hEy : Dy E = I * hi * Dy φ * E) (hEz : Dz E = I * hi * Dz φ * E)
    (ha : a * ai = 1) (hkx : Dx k = 0) (hky : Dy k = 0) (hkz : Dz k = 0)
    (hk8 : 8 * k = h * h * mi)
    (hHJ : hamiltonJacobiResidual3 Dt Dx Dy Dz mi V φ = 0)
    (hC : continuityResidual3 Dt Dx Dy Dz mi a φ = 0) :
    schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
      = -2 * fisherEL3 Dx Dy Dz k (a * a) (ai * ai) * (a * E) := by
  have key := residual_identity3 Dt Dx Dy Dz I h hi mi V a φ E hI hh hIx hIy hIz
    hhix hhiy hhiz hEt hEx hEy hEz
  rw [hHJ, hC] at key
  rw [fisher_el_eq_q3 Dx Dy Dz k a ai ha hkx hky hkz]
  have h0 : a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
      = a * (-2 * (-4 * k * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * ai) * (a * E)) := by
    rw [key, ← hk8]; grind
  have h2 : schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)
      = ai * (a * schrodingerResidual3 Dt Dx Dy Dz I h mi V (a * E)) := by grind
  rw [h2, h0]; grind

/-- The identities of the SymPy check in one, two and three dimensions: the Euler–Lagrange
expression of the Fisher density is `−4 k Δa / a` (ok1). The exact-with-Q statement (ok2) is
`wave_exact_with_q`, `wave_exact_with_q3`; the without-Q residual (ok3) is
`residual_is_minus_q`, `residual_is_minus_q3`. -/
theorem fisher_variation_is_bohm_potential :
    (∀ (D : Derivation R) (k a ai : R), a * ai = 1 → D k = 0 →
      fisherEL D k (a * a) (ai * ai) = -4 * k * D (D a) * ai) ∧
    (∀ (Dx Dy : Derivation R) (k a ai : R), a * ai = 1 → Dx k = 0 → Dy k = 0 →
      fisherEL2 Dx Dy k (a * a) (ai * ai) = -4 * k * (Dx (Dx a) + Dy (Dy a)) * ai) ∧
    (∀ (Dx Dy Dz : Derivation R) (k a ai : R), a * ai = 1 → Dx k = 0 → Dy k = 0 → Dz k = 0 →
      fisherEL3 Dx Dy Dz k (a * a) (ai * ai)
        = -4 * k * (Dx (Dx a) + Dy (Dy a) + Dz (Dz a)) * ai) :=
  ⟨fun D k a ai ha hk => fisher_el_eq_q D k a ai ha hk,
   fun Dx Dy k a ai ha hx hy => fisher_el_eq_q2 Dx Dy k a ai ha hx hy,
   fun Dx Dy Dz k a ai ha hx hy hz => fisher_el_eq_q3 Dx Dy Dz k a ai ha hx hy hz⟩

end VarietyFisher
