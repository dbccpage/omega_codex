import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Conjugators
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.PointSections

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def HCi : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), H1 p l X F Q → IsLineModelWithGoodReduction l X u a al →
  ¬ IsNonisotrivial p a → GeometricActsInnerOnKernel p X
def DegreeOnePlaceLaw : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => (∀ (g : HE.GK K) (x : HE.Cl K), x ^ Q = x → g x = x) → ∀ (n : ℕ) (X : MarkedExtension K n) (S : Set (ValuationSubring K)), S.Finite →
  InertiaInnerOutside X.π S → H1 p l X F Q → ∃ (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), IsLineModelWithGoodReduction l X u a al
def HCiOf : Prop := TowerGroupProperties → KummerCoverGroupFree → RestrictionToTripod → TripodEmbedsInTower → HIs → HFl → FirstTripodSectionsConstant → CurveExtensionsMeetPremises → HCi
def DegreeOnePlaceLawReduction : Prop := TowerGroupProperties → TowerMapIsMatch → HTu → MarkedExtensionRigidity → HCi → ExtensionInnerOrCurveOffFinite → DegreeOnePlaceLaw

end

end PuncturedLineSections
end G
end PadicSections
