import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem picZeroTorsionCard_eq_card {F : Type} [Field F] (k : Subfield F) (hk : IsAlgClosed k)
    (hf : IsFunField k F) (hv : ∀ (V : ValuationSubring F) (c : k), algebraMap k F c ∈ V)
    (n : ℕ) : picZeroTorsionCard F n = Nat.card (B.Pic0Tors k F n) := by
  rw [show picZeroTorsionCard F n = valuationPicZeroTorsionCard F n from rfl, tPicLeaf_holds k F hk hf hv n]
  rfl

end G
end PadicSections

end
