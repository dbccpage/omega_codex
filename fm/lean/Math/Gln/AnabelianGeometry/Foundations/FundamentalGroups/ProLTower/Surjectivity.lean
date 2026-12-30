import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CountAtEveryPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace TowerRestrictionSurjective

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat

theorem pSurj : TowerRestrictionSurjective₂ := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS h σ
  haveI : IsAlgClosure (CompositumWithConstants₂ p X.F) (HE.Cl K) := ⟨inferInstance, alg p X.F⟩
  haveI := isGalois_proLTower (kF (K := K) p) (CompositumWithConstants₂ p X.F) (HE.Cl K) l (PlacesOverExcludedSet p X)
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := CompositumWithConstants₂ p X.F) (K₁ := ProLTowerField p l X) (E := HE.Cl K) σ
  let g : HE.GK K := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun k =>
    τ.commutes ⟨algebraMap K (HE.Cl K) k, Subfield.subset_closure (Or.inl (X.F.algebraMap_mem k))⟩)
  refine ⟨⟨g, ?_⟩, fun t => ?_⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact τ.commutes ⟨x, Subfield.subset_closure (Or.inl hx)⟩
  · apply Subtype.ext
    rw [coe_towerRestriction_apply, ← hτ]
    exact (AlgEquiv.restrictNormal_commutes τ (ProLTowerField p l X) t).symm

end TowerRestrictionSurjective
end G
end PadicSections
