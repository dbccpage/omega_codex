import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def TowerComparisonWithTopology : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ (L : Type) [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
    (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)),
    GeometricFunctionFieldClauses p l X L S rs → TowerTopologyClause p l X L S rs

end AffineCurveCorrespondences
end G
end PadicSections
