import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Descent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem valuation_sub_logDeriv_le {C : Cv K Ω} {L : IntermediateField K Ω} {δ : C.F → C.F}
    (hδ : DerOn (C.FunctionSubfieldOver L) δ) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {s γ φ : C.F} (m z : ℤ)
    (hs : s ∈ C.FunctionSubfieldOver L) (hγ : γ ∈ C.FunctionSubfieldOver L) (hγv : V.1.valuation γ = V.1.valuation t ^ m)
    (hsv : V.1.valuation s ≤ V.1.valuation t ^ (-m))
    (hu : V.1.valuation (δ (s * γ)) ≤ V.1.valuation t ^ (-z)) :
    (V.1.valuation (φ - δ γ / γ) ≤ V.1.valuation t ^ (-z) →
      V.1.valuation (δ s + φ * s) ≤ V.1.valuation t ^ (-(m + z))) ∧
    (V.1.valuation s = V.1.valuation t ^ (-m) →
      V.1.valuation (δ s + φ * s) ≤ V.1.valuation t ^ (-(m + z)) →
      V.1.valuation (φ - δ γ / γ) ≤ V.1.valuation t ^ (-z)) := by
  have ht0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  have hγ0 : γ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hγv; exact zpow_ne_zero _ ht0 hγv.symm
  have hL := (hδ s hs γ hγ).2.2
  have e : δ s + φ * s = δ (s * γ) * γ⁻¹ + s * (φ - δ γ / γ) := by
    rw [hL]; field_simp; ring
  have hsplit : V.1.valuation t ^ (-(m + z)) = V.1.valuation t ^ (-z) * V.1.valuation t ^ (-m) := by
    rw [← zpow_add₀ ht0]; ring_nf
  have h1 : V.1.valuation (δ (s * γ) * γ⁻¹) ≤ V.1.valuation t ^ (-(m + z)) := by
    rw [map_mul, map_inv₀, hγv, ← zpow_neg, hsplit]
    gcongr
  refine ⟨fun h => ?_, fun hse h2 => ?_⟩
  · rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h1 ?_)
    rw [map_mul, hsplit, mul_comm (V.1.valuation t ^ (-z))]
    gcongr
  · have e2 : s * (φ - δ γ / γ) = (δ s + φ * s) - δ (s * γ) * γ⁻¹ := by rw [e]; ring
    have hb : V.1.valuation (s * (φ - δ γ / γ)) ≤ V.1.valuation t ^ (-(m + z)) := by
      rw [e2]; exact (Valuation.map_sub _ _ _).trans (max_le h2 h1)
    rw [map_mul, hse, hsplit] at hb
    set c := V.1.valuation t ^ (-m)
    have hc : c ≠ 0 := zpow_ne_zero _ ht0
    calc V.1.valuation (φ - δ γ / γ) = c⁻¹ * (c * V.1.valuation (φ - δ γ / γ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      _ ≤ c⁻¹ * (V.1.valuation t ^ (-z) * c) := by gcongr
      _ = V.1.valuation t ^ (-z) := by rw [mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end PadicSections.G.Mv
