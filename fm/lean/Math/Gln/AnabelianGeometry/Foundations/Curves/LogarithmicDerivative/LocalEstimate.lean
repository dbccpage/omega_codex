import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.BoundedPoles

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_twisted_derivation_local_bound {C : Cv K Ω} {L : IntermediateField K Ω} {δ : C.F → C.F}
    (hδ : DerOn (C.FunctionSubfieldOver L) δ) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {s γ φ : C.F} (m : ℤ)
    (hs : s ∈ C.FunctionSubfieldOver L) (hγ : γ ∈ C.FunctionSubfieldOver L) (hγv : V.1.valuation γ = V.1.valuation t ^ m)
    (hsv : V.1.valuation s ≤ V.1.valuation t ^ (-m)) (hu : δ (s * γ) ∈ V.1) :
    (φ - δ γ / γ ∈ V.1 → V.1.valuation (δ s + φ * s) ≤ V.1.valuation t ^ (-m)) ∧
    (V.1.valuation s = V.1.valuation t ^ (-m) →
      V.1.valuation (δ s + φ * s) ≤ V.1.valuation t ^ (-m) → φ - δ γ / γ ∈ V.1) := by
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hγv; exact zpow_ne_zero _ ht0 hγv.symm
  have hL := (hδ s hs γ hγ).2.2
  have e : δ s + φ * s = δ (s * γ) * γ⁻¹ + s * (φ - δ γ / γ) := by
    rw [hL]; field_simp; ring
  have h1 : V.1.valuation (δ (s * γ) * γ⁻¹) ≤ V.1.valuation t ^ (-m) := by
    rw [map_mul, map_inv₀, hγv, zpow_neg]
    exact mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 hu)
  refine ⟨fun h => ?_, fun hse h2 => ?_⟩
  · rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h1 ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h)).trans hsv
  · have e2 : s * (φ - δ γ / γ) = (δ s + φ * s) - δ (s * γ) * γ⁻¹ := by rw [e]; ring
    have hb : V.1.valuation (s * (φ - δ γ / γ)) ≤ V.1.valuation t ^ (-m) := by
      rw [e2]; exact (Valuation.map_sub _ _ _).trans (max_le h2 h1)
    rw [map_mul, hse] at hb
    set c := V.1.valuation t ^ (-m)
    have hc : c ≠ 0 := zpow_ne_zero _ ht0
    refine (ValuationSubring.valuation_le_one_iff _ _).1 ?_
    calc V.1.valuation (φ - δ γ / γ) = c⁻¹ * (c * V.1.valuation (φ - δ γ / γ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ ≤ c⁻¹ * c := by gcongr
      _ = 1 := inv_mul_cancel₀ hc

end PadicSections.G.Mv
