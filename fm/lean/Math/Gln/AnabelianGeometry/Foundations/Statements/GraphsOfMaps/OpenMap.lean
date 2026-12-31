import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.RationalUniformisers

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def DOo : Prop := H0 fun p l _ _ _ _ _ X Y C _ => (∀ g' ∈ GeometricGaloisSubgroup₃ p Y, ∃ g, (g, g') ∈ C) → Ope C
def DFl : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (r : HE.Cl K), Y.IsAdmissibleCurve p a → Y.F.toSubfield = SubfieldWithFiniteConstants p {r} a → IsGeometricUnitOnCurve p Y r → IsGeometricUnitOnCurve p Y (1 - r) →
  ∃ S₂ ⊆ Y.S, (⟨Y.F, S₂⟩ : Cv K).IsAdmissibleCurve p a ∧ IsTripodCoordinate p ⟨Y.F, S₂⟩ a r ∧ GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l ⟨Y.F, S₂⟩

end AffineCurveCorrespondences
end G
end PadicSections
