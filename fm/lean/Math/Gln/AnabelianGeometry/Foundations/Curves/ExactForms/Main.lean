import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DegreeInduction

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem hExact_holds : ExactFormHasBoundedPrimitive := by
  intro k F _ _ _ _ p _ _ _ g hF hg _ B hB h hform
  classical
  by_cases h0 : h = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [h0]⟩
  obtain ⟨H, hH⟩ := (CBaseT_base k F hF).2.2.1 h h0
  let E : HDiv k F := Finsupp.mapRange (fun x : ℤ => |x|) abs_zero H
  have hE0 : 0 ≤ E := Finsupp.le_def.2 fun W => by simp [E]
  have hin : InL ((p : ℤ) • B + E) h := by
    intro W t ht
    rw [hH W t ht]
    apply valuation_uniformizer_zpow_le_of_le ht
    have hBW : 0 ≤ B W := by simpa using (Finsupp.le_def.1 hB.1) W
    have h1 : 0 ≤ (p : ℤ) * B W := mul_nonneg (Nat.cast_nonneg _) hBW
    have h2 := neg_abs_le (H W)
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    linarith
  obtain ⟨f, hf, hd⟩ := exact_form_primitive_induction p hF hg hB (HDiv.deg E).toNat E hE0
    (Int.self_le_toNat _) h hform hin
  exact ⟨f, mem_riemannRochSpace_iff_inL₃.2 hf, hd⟩

end G
end PadicSections
