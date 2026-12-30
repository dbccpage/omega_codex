import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.KrullClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.QuotientIsomorphism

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

theorem inertia_fixed_in_layerTower (hB : twBase k L A l) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hL : layerTowerEq H) (x : twT k (towerLayerField H) A l (layerPlaces₂ H)) :
    (∀ τ ∈ (⋃ I ∈ towerInertiaGroupsOverSet l S, ((I ⊓ H : Subgroup (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S))),
        τ (layerTowerEquiv H hL x) = layerTowerEquiv H hL x) ↔
      ∀ τ ∈ (⋃ W : towerPlace k (towerLayerField H) A l (layerPlaces₂ H), ⋃ (_ : ∃ V ∈ layerPlaces₂ H \ ∅,
          W.1.comap (algebraMap (towerLayerField H) _) = V.1),
          (twStab W : Set (towerGaloisGroup₂ k (towerLayerField H) A l (layerPlaces₂ H)))), τ x = x := by
  have key : ∀ h : H, ((h : towerGaloisGroup₂ k L A l S) (layerTowerEquiv H hL x) = layerTowerEquiv H hL x ↔
      layerTowerAction H hL h x = x) := by
    intro h
    constructor
    · intro e1
      apply Subtype.ext
      rw [layerTowerAction_coe, e1, layerTowerEquiv_coe]
    · intro e1
      apply Subtype.ext
      have := congrArg Subtype.val e1
      rw [layerTowerAction_coe] at this
      rw [this, layerTowerEquiv_coe]
  constructor
  · intro hQ τ hτ
    obtain ⟨h, rfl⟩ := layerTowerAction_surjective H hL hH τ
    simp only [Set.mem_iUnion] at hτ
    obtain ⟨W, hW, hs⟩ := hτ
    have hI := (inertia_layer_correspondence k L A l S hB H hH hL h).2 ⟨W, hW, hs⟩
    obtain ⟨I, hI, hgI⟩ := hI
    refine (key h).1 (hQ _ ?_)
    simp only [Set.mem_iUnion]
    exact ⟨I, hI, ⟨hgI, h.2⟩⟩
  · intro hP τ hτ
    simp only [Set.mem_iUnion] at hτ
    obtain ⟨I, hI, hτI, hτH⟩ := hτ
    have := (inertia_layer_correspondence k L A l S hB H hH hL ⟨τ, hτH⟩).1 ⟨I, hI, hτI⟩
    obtain ⟨W, hW, hs⟩ := this
    refine (key ⟨τ, hτH⟩).2 (hP _ ?_)
    simp only [Set.mem_iUnion]
    exact ⟨W, hW, hs⟩

theorem restrictToUnramifiedTower_eq_one_iff (hB : twBase k L A l) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hL : layerTowerEq H) (g : H) :
    restrictToUnramifiedTower H hL g = 1 ↔ (g : towerGaloisGroup₂ k L A l S) ∈ inertiaClosureSubgroup H := by
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  haveI : IsGalois (towerLayerField H) (twT k (towerLayerField H) A l (layerPlaces₂ H)) := isGalois_proLTower k (towerLayerField H) A l (layerPlaces₂ H)
  have hJ := tower_restriction_kernel k (towerLayerField H) A l ∅ (layerPlaces₂ H) (twBase_towerLayerField hB H hH) (Set.empty_subset _)
    (layerTowerAction H hL g)
  rw [restrictToUnramifiedTower_one, hJ, mem_topologicalClosure_closure_iff_fixes, inertiaClosureSubgroup, mem_topologicalClosure_closure_iff_fixes]
  constructor
  · intro h y hy
    have h1 := h ((layerTowerEquiv H hL).symm y) ((inertia_fixed_in_layerTower H hB hH hL _).1 (by
      rw [RingEquiv.apply_symm_apply]; exact hy))
    apply (layerTowerEquiv H hL).symm.injective
    apply Subtype.ext
    rw [← h1, layerTowerAction_coe, RingEquiv.apply_symm_apply, layerTowerEquiv_symm_coe]
  · intro h x hx
    have h1 := h (layerTowerEquiv H hL x) ((inertia_fixed_in_layerTower H hB hH hL x).2 hx)
    apply Subtype.ext
    rw [layerTowerAction_coe, h1, layerTowerEquiv_coe]

end G
end PadicSections

end
