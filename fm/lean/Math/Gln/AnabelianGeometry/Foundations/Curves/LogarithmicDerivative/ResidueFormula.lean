import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRational
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicResidue
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residue_mul_dlog_eq_value_mul_order (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) {f g : C.F}
    (hf : f ∈ V.1) (hg : g ≠ 0) {Dg : C.Dv} (hD : B.IsDivOf Ω C.F g Dg) :
    Δ.rs V (f * Δ.dl g) = C.vl V f * (Dg V : Ω) := by
  have hCf := laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨τ, hτ⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex hC.1 V
  have hτ0 := uniformizer_ne_zero₄ hτ
  have hvτ := B.Voc_unif_ne_zero V hτ
  have hdτ := derivation_uniformizer_ne_zero₂ Δ hτ
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set c := C.vl V f
  set e := f - algebraMap Ω C.F c with he
  have hev : V.1.valuation e < 1 := C.valuation_sub_placeValue_lt_one_of_mem hC.1 hΩ V hf
  have hfe : f * Δ.dl g = c • Δ.dl g + e * Δ.dl g := by
    rw [he, Algebra.smul_def]; ring
  have hgv : V.1.valuation g = V.1.valuation τ ^ (Dg V) := hD V τ hτ
  rw [hfe, residue_smul_add hp hU hC Δ V, residue_dlog_eq_order hp hU hC Δ hCa0 V τ g hτ hg (Dg V) hgv]
  suffices h0 : Δ.rs V (e * Δ.dl g) = 0 by rw [h0, add_zero]
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V _).2 τ hτ]
  refine ((hCf V τ hτ).2.2.1 _ 0).1 ?_ 1 one_pos
  rw [neg_zero, zpow_zero]
  set m := Dg V
  set u := g * (τ ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero (zpow_ne_zero _ hτ0))
  have hgu : g = τ ^ m * u := by rw [hu]; field_simp
  have hvu : V.1.valuation u = 1 := by
    rw [hu, map_mul, map_inv₀, map_zpow₀, hgv]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hvτ)
  have hdu : V.1.valuation (Δ.dr u / Δ.dr τ) ≤ 1 := by
    have hb := (hCf V τ hτ).2.2.1 (Δ.dr u / Δ.dr τ) 0
    rw [neg_zero, zpow_zero] at hb
    refine hb.2 fun i hi => ?_
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by ring⟩
    rw [(hDe2 p K k Ω hp hU C hC Δ).2.2.1 V τ j u hτ]
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ j by omega) with h | h
    · rw [← h]; simp
    · have hu1 : V.1.valuation u ≤ V.1.valuation τ ^ (-(0 : ℤ)) := by
        rw [neg_zero, zpow_zero, hvu]
      rw [((hCf V τ hτ).2.2.1 u 0).1 hu1 j h, mul_zero]
  have hexp : e * Δ.dl g / Δ.dr τ = (m : C.F) * (e * τ⁻¹) + e * (Δ.dr u / Δ.dr τ) * u⁻¹ := by
    rw [hgu, coordinateLogDeriv_mul Δ (zpow_ne_zero _ hτ0) hu0, coordinateLogDeriv_zpow Δ hτ0]
    unfold CoordinateDerivation₂.dl
    field_simp
  rw [hexp]
  have hm : V.1.valuation (m : C.F) ≤ 1 := by
    have : ((m : C.F)) = algebraMap Ω C.F (m : Ω) := by simp
    rw [this]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  have he1 : V.1.valuation (e * τ⁻¹) ≤ 1 := by
    rw [map_mul, map_inv₀]
    have := hτ.2 e hev
    calc V.1.valuation e * (V.1.valuation τ)⁻¹ ≤ V.1.valuation τ * (V.1.valuation τ)⁻¹ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ hvτ
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc V.1.valuation (m : C.F) * V.1.valuation (e * τ⁻¹) ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  · rw [map_mul, map_mul, map_inv₀, hvu, inv_one, mul_one]
    calc V.1.valuation e * V.1.valuation (Δ.dr u / Δ.dr τ) ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

end PadicSections.G.Mv
