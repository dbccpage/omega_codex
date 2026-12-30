import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W]
  [TopologicalSpace W] [WRing p W]
include p

theorem isTopologicalRing_coefficient_ring : IsTopologicalRing W := by
  haveI := WRing.top (p := p) (R := W)
  haveI := WRing.fin (p := p) (R := W)
  exact IsModuleTopology.isTopologicalRing ℤ_[p] W

theorem exists_homeomorph_pi_padicInt : ∃ (ι : Type) (_ : Fintype ι), Nonempty (W ≃ₜ (ι → ℤ_[p])) := by
  haveI := WRing.top (p := p) (R := W)
  haveI := WRing.fin (p := p) (R := W)
  haveI := WRing.free (p := p) (R := W)
  haveI := IsModuleTopology.toContinuousAdd ℤ_[p] W
  let e := (Module.Free.chooseBasis ℤ_[p] W).equivFun
  exact ⟨_, inferInstance, ⟨
    { toEquiv := e.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }⟩⟩

theorem compactSpace_coefficient_ring : CompactSpace W := by
  obtain ⟨ι, _, ⟨h⟩⟩ := exists_homeomorph_pi_padicInt p W
  exact h.symm.compactSpace

theorem t2Space_of_wRing : T2Space W := by
  obtain ⟨ι, _, ⟨h⟩⟩ := exists_homeomorph_pi_padicInt p W
  exact h.isEmbedding.t2Space

end

section
variable {W : Type} [CommRing W] [TopologicalSpace W] [IsTopologicalRing W]

theorem continuous_linearMap_pi_fin {a b : ℕ} (β : (Fin a → W) →ₗ[W] (Fin b → W)) : Continuous β :=
  LinearMap.continuous_on_pi β

theorem isClosed_range_linearMap_pi_fin [CompactSpace W] [T2Space W] {a b : ℕ}
    (β : (Fin a → W) →ₗ[W] (Fin b → W)) : IsClosed (LinearMap.range β : Set (Fin b → W)) := by
  have h : (LinearMap.range β : Set (Fin b → W)) = β '' Set.univ := by
    ext y; simp
  rw [h]
  exact (isCompact_univ.image (continuous_linearMap_pi_fin β)).isClosed

theorem isClosedEmbedding_of_injective_linearMap [CompactSpace W] [T2Space W] {a b : ℕ}
    (β : (Fin a → W) →ₗ[W] (Fin b → W)) (hβ : Function.Injective β) :
    Topology.IsClosedEmbedding β :=
  (continuous_linearMap_pi_fin β).isClosedEmbedding hβ

end

end Hzk
end G
end PadicSections
