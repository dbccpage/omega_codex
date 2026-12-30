import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.RootsOfUnits
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def UnitOfOneZeroOnePole : Prop := Br → DivisorsDetectExponents → PadicSections.G.TowerMapDescent → DUn
def DZf : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (u : HE.Cl K), FiniteDimensional K X.F → u ∈ ConstantFieldCompositum₄ p X → u ≠ 0 →
  ∃ T : Finset (ValuationSubring (HE.Cl K)), ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → w.valuation u ≠ 1 → ∃ w' ∈ T, Same p X w w'
def DHs : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (a : ℕ) (w w' v : ValuationSubring (HE.Cl K)) (α : ℤ_[l]),
  FiniteDimensional K X.F → Y.IsAdmissibleCurve p a → IsGraphOfMapOverConstants p l X Y C → Same p X w w' → MapsToCuspWithExponent p l X Y C w v α → MapsToCuspWithExponent p l X Y C w' v α

end AffineCurveCorrespondences
end G
end PadicSections
