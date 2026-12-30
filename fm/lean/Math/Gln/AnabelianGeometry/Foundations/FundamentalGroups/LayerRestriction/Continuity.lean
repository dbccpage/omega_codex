import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.KrullTopology

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

variable (H : Subgroup (towerGaloisGroup₂ k L A l S))
attribute [local instance high] unramifiedSubtowerAlgebra layerSMulUnramifiedTower unramifiedSMulLayerTower layerSMulLayerTower
attribute [local instance] isScalarTower_unramifiedTower_layerTower normal_unramifiedTower₂ normal_layerTower

open scoped Topology

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem continuous_restrictToUnramifiedTower (hL : layerTowerEq H) : Continuous (restrictToUnramifiedTower H hL) := by
  classical
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  refine continuous_of_continuousAt_one (restrictToUnramifiedTower H hL) ?_
  intro N hN
  rw [map_one] at hN
  obtain ⟨s', hs'⟩ := exists_fixing_finset_subset_of_mem_nhds_one N hN
  let t : Finset (twT k L A l S) :=
    s'.image fun y : twT k (towerLayerField H) A l ∅ => ⟨(y : A), (hL _).1 (unramifiedTower_le_layerTower H y.2)⟩
  have hU := fixing_finset_mem_nhds_one (K := L) t (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have hU' : ((↑) : H → towerGaloisGroup₂ k L A l S) ⁻¹' {σ | ∀ x ∈ t, σ x = x} ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hU' ?_
  intro g hg
  apply hs'
  intro y hy
  apply Subtype.ext
  have h1 := restrictToUnramifiedTower_coe H hL g (y : A) y.2 ((hL _).1 (unramifiedTower_le_layerTower H y.2))
  have h2 := hg _ (Finset.mem_image_of_mem
    (fun y : twT k (towerLayerField H) A l ∅ => (⟨(y : A), (hL _).1 (unramifiedTower_le_layerTower H y.2)⟩ : twT k L A l S)) hy)
  exact h1.trans (congrArg Subtype.val h2)

end G
end PadicSections

end
