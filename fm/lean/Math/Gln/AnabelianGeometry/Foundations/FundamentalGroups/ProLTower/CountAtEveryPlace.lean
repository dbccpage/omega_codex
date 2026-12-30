import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CompositumInclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.ContinuityStatement

noncomputable section

namespace PadicSections
namespace G
namespace TowerPlaceCountReduction

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat

def TowerCountAtEveryPlace : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ h : Stab p l X, TowerPlacesClause p l X (CompositumWithConstants₂ p X.F) (PlacesOverExcludedSet p X) (rs p l X h)

theorem br2_of (h1 : TowerStable) (h2 : PFun) (h3 : PlacesOverExcludedFinite) (h4 : TowerRestrictionKernel₃) (h5 : TowerRestrictionSurjective₂) (h6 : TowerFrobeniusElements) (h7 : TowerExcludedSetHypothesis)
    (h8 : PLift) (h9 : TowerCountAtEveryPlace) (h10 : TowerComparisonWithTopology) : GeometricFunctionFieldTowerExists := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS
  have hst := h1 p l hpl ka K hK X hX hS
  have hc := h9 p l hpl ka K hK X hX hS hst
  have hC : GeometricFunctionFieldClauses p l X (CompositumWithConstants₂ p X.F) (PlacesOverExcludedSet p X) (rs p l X hst) := ⟨compat p X.F,
    range_eq p X.F, h2 p l hpl ka K hK X hX, alg p X.F, h3 p l hpl ka K hK X hX hS,
    fun w V hw => pl p X w V hw, fun g t => coe_towerRestriction_apply p l X hst g t, h4 p l hpl ka K hK X hX hS hst,
    h5 p l hpl ka K hK X hX hS hst, h6 p l hpl ka K hK X hX hS hst, fun a ha => ⟨h7 p l hpl ka K hK X a ha,
    h8 p l hpl ka K hK X a ha, fun dg g₀ hF g n v hn hg =>
      hc a ha.2.2.1 ha.2.2.2.1 v.1 (dg v) v.2.1 (hF v).1 g n hn hg⟩⟩
  exact ⟨CompositumWithConstants₂ p X.F, inferInstance, inferInstance, inferInstance, PlacesOverExcludedSet p X, rs p l X hst, hC, hc,
    h10 p l hpl ka K hK X hX hS _ _ _ hC⟩

end TowerPlaceCountReduction

namespace AffineCurveCorrespondences

theorem towerComparisonOfRefined_holds : TowerComparisonOfRefined := by
  intro h p l _ _ hpl ka K _ _ _ _ _ hK X hX hS
  obtain ⟨L, i1, i2, i3, S, rs, hC, -, -⟩ := h p l hpl ka K hK X hX hS
  exact ⟨L, i1, i2, i3, S, rs, hC⟩

end AffineCurveCorrespondences
end G
end PadicSections
