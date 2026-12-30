import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.DegreeOnePlaces
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.Reduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem constExtDegreeOnePlace_holds : ConstExtDegreeOnePlace := by
  intro p hp ka K _ _ _ _ _ hK f K1 hCE _ _ ka1 _ _ _ _ hK1 hcard x0 hdeg
  have hf : 0 < f := hCE.1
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
  exact ⟨x1, deg_eq_one_of_frobenius_mem_fixingSubgroup K1 ka1 hK1 w x1 rfl g hg1 (Nat.card ka ^ f)
    (hq2.trans (Nat.le_self_pow hf.ne' _)) hcard.ge hg⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
