import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def DLn : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (y : HE.Cl K),
  (ConstantFieldCompositum₄ p Y : Set (HE.Cl K)) = Subfield.closure (insert y (HE.kSet (K := K) p)) → y ∉ HE.kSet (K := K) p →
  (∀ v : ValuationSubring (HE.Cl K), v ≠ ⊤ →
    (∀ c ∈ HE.kSet (K := K) p, v.valuation (y - c) < 1 → RamifiedWittVectors.IsUniformiserOfSubfield (ConstantFieldCompositum₄ p Y) v (y - c)) ∧ (1 < v.valuation y → RamifiedWittVectors.IsUniformiserOfSubfield (ConstantFieldCompositum₄ p Y) v y⁻¹)) ∧
  ∀ v v' : ValuationSubring (HE.Cl K), v ≠ ⊤ → v' ≠ ⊤ →
    ((∃ c ∈ HE.kSet (K := K) p, v.valuation (y - c) < 1 ∧ v'.valuation (y - c) < 1) ∨ (1 < v.valuation y ∧ 1 < v'.valuation y)) → Same p Y v v'

end AffineCurveCorrespondences
end G
end PadicSections
