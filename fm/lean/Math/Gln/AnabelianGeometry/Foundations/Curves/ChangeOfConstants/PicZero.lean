import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.PlaceDegree
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.PicZeroTorsion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem picZeroEquivOfPlaceDegree_holds : PicZeroEquivOfPlaceDegree := by
  intro K₁ K₂ F _ _ _ _ _ h _
  exact ⟨pic0EquivOfConstantsEquiv (constantsRingEquiv₂ h) (constantsRingEquiv₂_spec h)⟩

theorem picHypConstantsChange_holds : PicHypConstantsChange := picHypConstantsChange_of placeDegreeConstantsChange_holds picZeroEquivOfPlaceDegree_holds

theorem card_pic0Tors_eq_of_sameAlgebraMapRange (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F]
    [Algebra K₂ F] (h : SameAlgebraMapRange K₁ K₂ F) (n : ℕ) :
    Nat.card (Pic0Tors K₁ F n) = Nat.card (Pic0Tors K₂ F n) :=
  card_pic0Tors_constantsChange placeDegreeConstantsChange_holds picZeroEquivOfPlaceDegree_holds K₁ K₂ F h n

end G
end PadicSections

end
