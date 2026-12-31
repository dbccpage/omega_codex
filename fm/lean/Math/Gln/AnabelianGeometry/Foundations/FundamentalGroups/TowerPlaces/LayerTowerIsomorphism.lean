import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Surjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.KrullHausdorff
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.KrullTopology
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace LayerTowerGroupIso

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

open scoped Topology

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem continuous_layerTowerAction (hL : layerTowerEq H) : Continuous (layerTowerAction H hL) := by
  classical
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  refine continuous_of_continuousAt_one (layerTowerAction H hL) ?_
  intro N hN
  rw [map_one] at hN
  obtain ⟨s', hs'⟩ := exists_fixing_finset_subset_of_mem_nhds_one N hN
  let t : Finset (twT k L A l S) := s'.image fun y => layerTowerEquiv H hL y
  have hU := fixing_finset_mem_nhds_one (K := L) t (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have hU' : ((↑) : H → towerGaloisGroup₂ k L A l S) ⁻¹' {σ | ∀ x ∈ t, σ x = x} ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hU' ?_
  intro g hg
  apply hs'
  intro y hy
  apply Subtype.ext
  rw [layerTowerAction_coe]
  have h2 := hg _ (Finset.mem_image_of_mem (fun y => layerTowerEquiv H hL y) hy)
  rw [h2, layerTowerEquiv_coe]

theorem layerTowerAction_injective (hL : layerTowerEq H) : Function.Injective (layerTowerAction H hL) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  refine AlgEquiv.ext fun z => ?_
  have h := congrArg (fun σ => ((σ ((layerTowerEquiv H hL).symm z) : twT k (towerLayerField H) A l (layerPlaces₂ H)) : A)) hg
  simp only [layerTowerAction_coe, RingEquiv.apply_symm_apply, AlgEquiv.one_apply,
    layerTowerEquiv_symm_coe] at h
  exact Subtype.ext h

end LayerTowerGroupIso
end G
end PadicSections

namespace PadicSections
namespace G
namespace LayerTowerGroupIso

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))

def layerTowerGroupEquiv (hB : twBase k L A l) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (hL : layerTowerEq H) :
    H ≃ₜ* towerGaloisGroup₂ k (towerLayerField H) A l (layerPlaces₂ H) :=
  haveI : CompactSpace (towerGaloisGroup₂ k L A l S) := (compact_totallyDisconnected_towerGroup k L A l S).1
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H hH).isCompact
  haveI : T2Space (towerGaloisGroup₂ k (towerLayerField H) A l (layerPlaces₂ H)) :=
    t2Space_tower_galois_group k (towerLayerField H) A l (layerPlaces₂ H) (twBase_towerLayerField hB H hH).2.2.2.1
  let e := MulEquiv.ofBijective (layerTowerAction H hL) ⟨layerTowerAction_injective H hL, layerTowerAction_surjective H hL hH⟩
  let h := (continuous_layerTowerAction H hL).homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

theorem layerTowerGroupEquiv_apply (hB : twBase k L A l) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hL : layerTowerEq H) (g : H) : layerTowerGroupEquiv H hB hH hL g = layerTowerAction H hL g := rfl

end LayerTowerGroupIso
end G
end PadicSections
