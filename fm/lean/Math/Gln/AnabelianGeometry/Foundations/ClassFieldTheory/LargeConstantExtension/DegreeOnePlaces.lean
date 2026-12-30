import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.DegreeOneCriterion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem comap_comap_eq_below₂ {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K))
    (W : ValuationSubring (HE.Cl K)) :
    (W.comap (K1.val : K1 →+* HE.Cl K)).comap (algebraMap K K1) = HE.below W := by
  ext a
  simp [HE.below]

theorem cFDBigDegSL_holds : SepConstExtPlacesOverDegreeOne := by
  intro p hp ka K _ _ _ _ _ hK M
  refine ⟨∏ v ∈ M, v.deg, Finset.prod_pos (fun v _ => (base_holds ka K hK).2.2.2.2.2.2.1 v |>.1), ?_⟩
  intro f hf hdvd K1 hCE hfd hsep ka1 _ _ _ _ hK1 hcard w v hv hwv
  have hd : v.deg ∣ f := (Finset.dvd_prod_of_mem _ hv).trans hdvd
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₃ (E := K1) (L := HE.Cl K) w.1
  have hW' : W.comap (K1.val : K1 →+* HE.Cl K) = w.1 := hW
  have hbW : HE.below W = v.1 := by
    rw [← comap_comap_eq_below₂ K1 W, hW']; exact hwv
  obtain ⟨g, hg1, hg⟩ := exists_frobenius_pow_mem_fixingSubgroup p hp ka K hK v W hbW f hf hd K1 hCE
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  exact deg_eq_one_of_frobenius_mem_fixingSubgroup K1 ka1 hK1 W w hW'.symm g hg1 (Nat.card ka ^ f)
    (hq2.trans (Nat.le_self_pow hf.ne' _)) hcard.ge hg

theorem sepConstExtExistsDegreeOnePlace_holds : SepConstExtExistsDegreeOnePlace := by
  intro p hp ka K _ _ _ _ _ hK x0 hdeg f hf K1 hCE hfd hsep ka1 _ _ _ _ hK1 hcard
  obtain ⟨w, hbw, -⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK x0
  obtain ⟨g, hg1, hg⟩ := exists_frobenius_pow_mem_fixingSubgroup p hp ka K hK x0 w hbw f hf (by rw [hdeg]; exact one_dvd f)
    K1 hCE
  set w1 : ValuationSubring K1 := w.comap (K1.val : K1 →+* HE.Cl K) with hw1
  have hover : w1.comap (algebraMap K K1) = x0.1 := by
    rw [hw1, comap_comap_eq_below₂, hbw]
  have hw1t : w1 ≠ ⊤ := by
    intro h
    apply x0.2.2
    rw [← hover, h]
    ext a
    simp
  let x1 : B.HPlace ka1 K1 := ⟨w1, fun c => algebraMap_finiteField_mem_valuationSubring₃ hp w1 c, hw1t⟩
  have hq2 : 2 ≤ Nat.card ka := Finite.one_lt_card
  exact ⟨x1, hover, deg_eq_one_of_frobenius_mem_fixingSubgroup K1 ka1 hK1 w x1 rfl g hg1 (Nat.card ka ^ f)
    (hq2.trans (Nat.le_self_pow hf.ne' _)) hcard.ge hg⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
