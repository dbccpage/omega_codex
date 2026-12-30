import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Descent02
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem deriv_div_deriv_uniformizer_mem_place (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {t : C.F}
    (ht : B.IsUnif V t) {u : C.F} (hu : u ∈ V.1) : Δ.dr u / Δ.dr t ∈ V.1 := by
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht
  have h3 := (hDe2 p K k Ω hp hU C hC Δ).2.2.1 V t
  have hu0 : ∀ j : ℤ, 0 < j → C.cf V t j u = 0 := by
    have := (hcf.2.2.1 u 0).1 (by
      rw [neg_zero, zpow_zero]; exact (ValuationSubring.valuation_le_one_iff _ _).2 hu)
    exact this
  have hv := (hcf.2.2.1 (Δ.dr u / Δ.dr t) 0).2 (by
    intro j hj
    have e := h3 (j - 1) u ht
    rw [sub_add_cancel] at e
    rw [e]
    by_cases hj1 : j = 1
    · subst hj1; simp
    · rw [hu0 (j - 1) (by omega), mul_zero])
  rw [neg_zero, zpow_zero] at hv
  exact (ValuationSubring.valuation_le_one_iff _ _).1 hv

theorem curve_logDeriv_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {a b : C.F} (ha : a ≠ 0) (hb : b ≠ 0) : Δ.dl (a * b) = Δ.dl a + Δ.dl b := by
  unfold CoordinateDerivation₂.dl
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem curve_logDeriv_inv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {a : C.F} (ha : a ≠ 0) : Δ.dl a⁻¹ = -Δ.dl a := by
  have h := curve_logDeriv_mul Δ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : Δ.dl 1 = 0 := by unfold CoordinateDerivation₂.dl; rw [Derivation.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination (-1 : C.F) * h

theorem curve_logDeriv_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {a : C.F} (ha : a ≠ 0) (n : ℕ) : Δ.dl (a ^ n) = (n : C.F) * Δ.dl a := by
  induction n with
  | zero => unfold CoordinateDerivation₂.dl; simp
  | succ n ih =>
    rw [pow_succ, curve_logDeriv_mul Δ (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem curve_logDeriv_zpow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {a : C.F} (ha : a ≠ 0) (m : ℤ) : Δ.dl (a ^ m) = (m : C.F) * Δ.dl a := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, curve_logDeriv_pow Δ ha]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, curve_logDeriv_inv Δ (pow_ne_zero _ ha), curve_logDeriv_pow Δ ha]
    push_cast; ring

end PadicSections.G.Mv
