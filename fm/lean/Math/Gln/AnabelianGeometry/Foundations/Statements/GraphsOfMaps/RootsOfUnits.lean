import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.RationalUniformisers

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def DNr : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a e : ℕ) (f φ : HE.Cl K), Y.IsAdmissibleCurve p a → IsGeometricUnitOnCurve p Y f → φ ^ l ^ e = f → ∀ g ∈ GeometricProLKernelSet p l Y, g φ = φ
def DNrOf : Prop := TaK → DNr
def DCt : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)), FiniteDimensional K X.F → IsGraphOfMapOverConstants p l X Y C →
  ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → IsOpen {g : HE.GK K | ∃ g' ∈ U, (g, g') ∈ C}

end AffineCurveCorrespondences
end G
end PadicSections
