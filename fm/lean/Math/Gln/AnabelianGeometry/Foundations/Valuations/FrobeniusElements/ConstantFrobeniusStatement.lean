import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceDegrees
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FrobeniusFixedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def FrC : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (a : ℕ) (C : IntermediateField K (HE.Cl K)), 1 ≤ a → FiniteDimensional K C →
  (∀ c ∈ HE.kSet (K := K) p, c ∈ C ↔ c ^ p ^ a = c) → ∃ h ∈ C.fixingSubgroup, ∀ c ∈ HE.kSet (K := K) p, h c = c ^ p ^ a

def ZetaPolynomialReductionOfFrobenius : Prop := FrC → BrK → ZetaPolynomialReduction

end AffineCurveCorrespondences
end G
end PadicSections
