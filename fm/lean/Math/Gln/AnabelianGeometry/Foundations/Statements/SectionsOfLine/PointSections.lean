import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Conjugators
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.WordLengthFiltration
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def PointSectionsMeetPremises : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∀ μ : HE.Cl K, μ ∉ FiniteMarkedPoints a → (∀ g : HE.GK K, g μ = μ) →
  ∃ (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)), IsPuncturedLineSection l a s ∧ IsUnramifiedSectionOutside l a s S ∧ FixesPlaceOverPoint l a s μ
def CurveExtensionsMeetPremises : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → PointsDistinctAtPlace a u →
  ∃ (X : MarkedExtension K n) (S : Set (ValuationSubring K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), S.Finite ∧ InertiaInnerOutside X.π S ∧ H1 p l X F Q ∧ IsLineModelWithGoodReduction l X u a al
def PointSectionsReduction : Prop := AuxiliaryStatementNine → AuxiliaryStatement₃ → PointSectionsMeetPremises
def CurveExtensionsReduction : Prop := AuxiliaryStatementNine → HTu → CurveExtensionsMeetPremises

end

end PuncturedLineSections
end G
end PadicSections
