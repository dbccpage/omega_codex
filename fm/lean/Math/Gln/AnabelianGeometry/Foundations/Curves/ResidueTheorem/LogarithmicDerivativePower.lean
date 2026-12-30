import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem residue_eq_zero_of_regular (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (V : C.CurvePlace₂) (h : C.F) (hh : V.1.valuation (h / Δ.dr (un C V)) ≤ 1) : Δ.rs V h = 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have h3 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) ht).2.2.1 (h / Δ.dr (un C V)) 0
  unfold CoordinateDerivation₂.rs
  refine (h3.1 (by rw [neg_zero, zpow_zero]; exact hh)) 1 (by norm_num)

theorem residue_logDeriv_uniformizer (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (hCa : CartierOperatorStatement) (V : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif V τ) : Δ.rs V (Δ.dl τ) = 1 := by
  have h := ((hCa p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V (Δ.dl τ)).2 τ hτ
  rw [h]
  have hd := derivation_uniformizer_ne_zero₂ Δ hτ
  have : Δ.dl τ / Δ.dr τ = τ⁻¹ := by
    unfold CoordinateDerivation₂.dl; field_simp
  rw [this]
  exact laurentCoeff_one_uniformizer_inv hp hU hC V τ hτ

end

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

theorem coordinateLogDeriv_mul {a b : C.F} (ha : a ≠ 0) (hb : b ≠ 0) : Δ.dl (a * b) = Δ.dl a + Δ.dl b := by
  unfold CoordinateDerivation₂.dl
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem coordinateLogDeriv_inv {a : C.F} (ha : a ≠ 0) : Δ.dl a⁻¹ = -Δ.dl a := by
  have h := coordinateLogDeriv_mul Δ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : Δ.dl 1 = 0 := by unfold CoordinateDerivation₂.dl; rw [Derivation.map_one_eq_zero, zero_div]
  rw [h1] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem coordinateLogDeriv_pow {a : C.F} (ha : a ≠ 0) (m : ℕ) : Δ.dl (a ^ m) = (m : C.F) * Δ.dl a := by
  induction m with
  | zero => unfold CoordinateDerivation₂.dl; simp
  | succ m ih =>
    rw [pow_succ, coordinateLogDeriv_mul Δ (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem coordinateLogDeriv_zpow {a : C.F} (ha : a ≠ 0) (n : ℤ) : Δ.dl (a ^ n) = (n : C.F) * Δ.dl a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, coordinateLogDeriv_pow Δ ha]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, coordinateLogDeriv_inv Δ (pow_ne_zero _ ha), coordinateLogDeriv_pow Δ ha]
    push_cast; ring

end PadicSections.G.Mv
