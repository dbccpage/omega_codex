import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.FrobeniusAtZeros

namespace PadicSections
namespace G
namespace TripodCharacterSums

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums AffineCurveCorrespondences

def CorrespondenceOverFinitePlaces : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a : ℕ) (y : HE.Cl K),
  FiniteDimensional K F → Y.IsAdmissibleCurve p a → IsTripodCoordinate p Y a y → Cor p l ⟨F, Set.univ⟩ Y C → ∃ S : Set (ValuationSubring F), S.Finite ∧ Cor p l ⟨F, S⟩ Y C
def FinTOf : Prop := FrobeniusAtZerosFiniteness → DCu → CuspInertiaElementExists → CuspInertiaMeetDecomposition → CorrespondenceOverFinitePlaces

end TripodCharacterSums
end G
end PadicSections
