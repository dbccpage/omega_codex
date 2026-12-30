import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.InertiaReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.VanishingAtManyPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionZeros

theorem kz_eq_compositum (p : ℕ) [Fact p.Prime] :
    HE.kz (F := ZMod p) p = ConstantFieldCompositum₃ (ZMod p) (RatFunc (ZMod p)) := by
  unfold HE.kz ConstantFieldCompositum₃
  congr 1
  ext x
  simp only [HE.kSet, constSet, Nat.card_zmod, Set.mem_ofPred_eq]

theorem zero_fin (p : ℕ) [Fact p.Prime] (E : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))
    (hE : E = ConstantFieldCompositum₃ (ZMod p) (RatFunc (ZMod p))) (t : E) (ht : t ≠ 0) :
    {w : ValuationSubring E | w.valuation t < 1}.Finite := by
  subst hE
  letI := constantExtensionAlgebra (ZMod p) (RatFunc (ZMod p))
  haveI : IsAlgClosed (closureConstantSubfield (ZMod p) (RatFunc (ZMod p))) := isAlgClosed_closureConstantSubfield (ZMod p) (RatFunc (ZMod p))
  have hF := constantExtension_isFunField (ZMod p) (RatFunc (ZMod p)) (ratFunc_isFunctionField p)
  have hfin := finite_places_valuation_lt_one hF ht
  refine (hfin.image (fun P => P.1)).subset ?_
  intro w hw
  have hwtop : w ≠ ⊤ := by
    intro h
    exact ((GeometricFixedMaximalIdeal.vlt w ht).1 hw).2 (by rw [h]; exact ValuationSubring.mem_top _)
  exact ⟨⟨w, fun c => constantInConstExt_mem_valuationSubring w c, hwtop⟩, hw, rfl⟩

end ConstantExtensionZeros

theorem finitelyManyZeros_holds : FinitelyManyZeros := fun p _ t ht =>
  ConstantExtensionZeros.zero_fin p _ (ConstantExtensionZeros.kz_eq_compositum p) t ht

end G
end PadicSections
