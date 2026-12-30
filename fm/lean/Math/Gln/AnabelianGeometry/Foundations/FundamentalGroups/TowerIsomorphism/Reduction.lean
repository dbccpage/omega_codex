import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

def TowerCoveredByLayers : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    Algebra.IsAlgebraic L A → ∀ x : maximalProLExtension k L A l, ∃ H : Subgroup (fullTowerGaloisGroup k L A l),
      IsOpen (H : Set (fullTowerGaloisGroup k L A l)) ∧ H.Normal ∧ x ∈ fixedLayer H

def LayerHasNonConstant : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsFunField k L → ∀ H : Subgroup (fullTowerGaloisGroup k L A l), ∃ y ∈ fixedLayer H, ∀ c : k, y ≠ proLTowerConstant k L A l c

def MemAllPlacesConstant : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsAlgClosed k → ∀ x : maximalProLExtension k L A l, (∀ W : fullTowerPlace k L A l, x ∈ W.1) → ∃ c : k, x = proLTowerConstant k L A l c

def LayerMapsGlueToIso : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    towerPairHypotheses p l k L A k' L' A' al → TowerLayerFieldMaps al be →
    ∃ t : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l, (∀ (g : fullTowerGaloisGroup k L A l) (x : maximalProLExtension k L A l),
      al g (t x) = t (g x)) ∧ ∀ (W : fullTowerPlace k L A l) (x : maximalProLExtension k L A l), x ∈ W.1 ↔ t x ∈ (be W).1

theorem towerIsomorphismExists_of (hC : LayerMapsGlueToIso) (hW : MemAllPlacesConstant) : TowerIsomorphismExists := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be h _hb _ha hg
  obtain ⟨t, ht, hW'⟩ := hC p l k L A k' L' A' al be h hg
  refine ⟨t, ?_, ?_, ht⟩
  · intro c
    obtain ⟨c', hc'⟩ := hW k' L' A' l h.2.2.2.2.1.1 (t (proLTowerConstant k L A l c)) (fun W' => by
      have := (hW' (be.symm W') (proLTowerConstant k L A l c)).1 ((be.symm W').2.2 c)
      rwa [Equiv.apply_symm_apply] at this)
    exact ⟨c', hc'⟩
  · intro c'
    obtain ⟨c, hc⟩ := hW k L A l h.2.2.2.1.1 (t.symm (proLTowerConstant k' L' A' l c')) (fun W => by
      rw [hW' W, RingEquiv.apply_symm_apply]; exact (be W).2.2 c')
    refine ⟨c, ?_⟩
    show t (proLTowerConstant k L A l c) = proLTowerConstant k' L' A' l c'
    rw [← hc, RingEquiv.apply_symm_apply]

theorem towerIsomorphismExists_of4 (hC : TowerCoveredByLayers → LayerHasNonConstant → LayerMapsGlueToIso) (hCov : TowerCoveredByLayers)
    (hN : LayerHasNonConstant) (hW : MemAllPlacesConstant) : TowerIsomorphismExists :=
  towerIsomorphismExists_of (hC hCov hN) hW

end G
end PadicSections

end
