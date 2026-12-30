import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlaceValueQuotient

open PadicSections.B PadicSections.V

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem lt_one_iff (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    have hv0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 hv0), not_le]

theorem push_mem (τ : ConstantPreservingAut₃ Om F) (V : HPlace Om F) (h : HPlace.push τ V = V) (x : F) :
    τ.σ x ∈ V.1 ↔ x ∈ V.1 := by
  have h1 := congrArg Subtype.val h
  have h2 : τ.σ x ∈ (HPlace.push τ V).1 ↔ τ.σ x ∈ V.1 := by rw [h1]
  rw [← h2]
  change τ.σ.symm (τ.σ x) ∈ V.1 ↔ _
  rw [RingEquiv.symm_apply_apply]

theorem push_lt (τ : ConstantPreservingAut₃ Om F) (V : HPlace Om F) (h : HPlace.push τ V = V) (x : F) :
    V.1.valuation (τ.σ x) < 1 ↔ V.1.valuation x < 1 := by
  rw [lt_one_iff, lt_one_iff, ← map_inv₀, push_mem τ V h, map_eq_zero_iff _ τ.σ.injective]

theorem val_act (τ : ConstantPreservingAut₃ Om F) (σ : Om →+* Om)
    (hτ : ∀ c : Om, τ.σ (algebraMap Om F c) = algebraMap Om F (σ c)) (V : HPlace Om F)
    (h : HPlace.push τ V = V) (hdeg : V.deg = 1) {f : F} (hf : V.1.valuation f = 1) :
    UnitValueAtPlace V (τ.σ f) = σ (UnitValueAtPlace V f) := by
  have hs := isValue_unitValueAtPlace V hdeg hf
  apply unitValueAtPlace_eq_of_value _ ((map_ne_zero σ).2 (unitValueAtPlace_ne_zero V f))
  unfold IsValueAtPlace at hs ⊢
  rw [← hτ, ← map_sub, push_lt τ V h]
  exact hs

theorem val_mul (V : HPlace Om F) (hdeg : V.deg = 1) {f f' : F} (hf : V.1.valuation f = 1)
    (hf' : V.1.valuation f' = 1) :
    UnitValueAtPlace V (f * f') = UnitValueAtPlace V f * UnitValueAtPlace V f' := by
  have hs := isValue_unitValueAtPlace V hdeg hf
  have hs' := isValue_unitValueAtPlace V hdeg hf'
  apply unitValueAtPlace_eq_of_value _ (mul_ne_zero (unitValueAtPlace_ne_zero V f) (unitValueAtPlace_ne_zero V f'))
  unfold IsValueAtPlace at hs hs' ⊢
  have e : f * f' - algebraMap Om F (UnitValueAtPlace V f * UnitValueAtPlace V f') =
      f * (f' - algebraMap Om F (UnitValueAtPlace V f')) +
        algebraMap Om F (UnitValueAtPlace V f') * (f - algebraMap Om F (UnitValueAtPlace V f)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hf, one_mul]; exact hs'
  · rw [map_mul]
    have hc : V.1.valuation (algebraMap Om F (UnitValueAtPlace V f')) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hs

def ev (eta P : HPlace Om F) (f : F) : Om := UnitValueAtPlace eta f / UnitValueAtPlace P f

theorem ev_ne (eta P : HPlace Om F) (f : F) : ev eta P f ≠ 0 :=
  div_ne_zero (unitValueAtPlace_ne_zero eta f) (unitValueAtPlace_ne_zero P f)

theorem ev_mul (eta P : HPlace Om F) (he : eta.deg = 1) (hP : P.deg = 1) {f f' : F}
    (hf : eta.1.valuation f = 1 ∧ P.1.valuation f = 1)
    (hf' : eta.1.valuation f' = 1 ∧ P.1.valuation f' = 1) :
    ev eta P (f * f') = ev eta P f * ev eta P f' := by
  unfold ev
  rw [val_mul eta he hf.1 hf'.1, val_mul P hP hf.2 hf'.2]
  field_simp [unitValueAtPlace_ne_zero]

theorem ev_act (eta P : HPlace Om F) (he : eta.deg = 1) (hP : P.deg = 1) (τ : ConstantPreservingAut₃ Om F)
    (σ : Om →+* Om) (hτ : ∀ c : Om, τ.σ (algebraMap Om F c) = algebraMap Om F (σ c))
    (h1 : HPlace.push τ eta = eta) (h2 : HPlace.push τ P = P) {f : F}
    (hf : eta.1.valuation f = 1 ∧ P.1.valuation f = 1) :
    ev eta P (τ.σ f) = σ (ev eta P f) := by
  unfold ev
  rw [val_act τ σ hτ eta h1 he hf.1, val_act τ σ hτ P h2 hP hf.2, map_div₀]

theorem ev_ev (eta P : HPlace Om F) (hne : eta ≠ P) (he : eta.deg = 1) (hP : P.deg = 1) {f : F}
    (hf : eta.1.valuation f = 1 ∧ P.1.valuation f = 1) :
    IsValueOnDivisor f (Finsupp.single eta 1 - Finsupp.single P 1) (ev eta P f) := by
  classical
  refine ⟨fun V => UnitValueAtPlace V f, fun V hV => ?_, ?_⟩
  · have hV' : V = eta ∨ V = P := by
      by_contra hc
      push_neg at hc
      apply (Finsupp.mem_support_iff.mp hV)
      simp [Finsupp.single_apply, hc.1.symm, hc.2.symm, Ne.symm hc.1, Ne.symm hc.2]
    refine ⟨?_, unitValueAtPlace_ne_zero V f⟩
    rcases hV' with rfl | rfl
    · exact isValue_unitValueAtPlace _ he hf.1
    · exact isValue_unitValueAtPlace _ hP hf.2
  · rw [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.prod_add_index' (fun _ => zpow_zero _)
      (fun V a b => zpow_add₀ (unitValueAtPlace_ne_zero V f) a b), Finsupp.prod_single_index (zpow_zero _),
      Finsupp.prod_single_index (zpow_zero _), zpow_one, zpow_neg, zpow_one, ev, div_eq_mul_inv]

end TwoPlaceValueQuotient
end G
end PadicSections
