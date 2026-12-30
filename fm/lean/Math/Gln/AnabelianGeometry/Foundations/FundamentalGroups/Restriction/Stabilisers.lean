import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerInclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.StabiliserImage
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionStabilizerProof

open B FrattiniFrame TowerRestriction PlacesAboveRestriction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem stab (l : ℕ) (S₀ S₁ : Set (HPlace k L)) (hS : S₀ ⊆ S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hf : ∀ si, IsRes l si (f si)) :
    (∀ W₀ : towerPlace k L A l S₀, ∃ W₁ : towerPlace k L A l S₁, Above k L A l W₁ W₀) ∧
    (∀ W₁ : towerPlace k L A l S₁, ∃ W₀ : towerPlace k L A l S₀, Above k L A l W₁ W₀) ∧
    ∀ (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀), Above k L A l W₁ W₀ →
      (twStab W₁).map f = twStab W₀ := by
  let _ : Algebra (twT k L A l S₀) (twT k L A l S₁) := (inc l hS).toRingHom.toAlgebra
  have ham : ∀ y, algebraMap (twT k L A l S₀) (twT k L A l S₁) y = inc l hS y := fun y => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : IsScalarTower L (twT k L A l S₀) (twT k L A l S₁) :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [ham]; exact ((inc l hS).commutes x).symm
  have : IsGalois L (twT k L A l S₁) := twT_isGalois k L A l S₁
  have : IsGalois (twT k L A l S₀) (twT k L A l S₁) := IsGalois.tower_top_of_isGalois L _ _
  have : Algebra.IsAlgebraic (twT k L A l S₀) (twT k L A l S₁) := inferInstance
  have hk : ∀ c : k, algebraMap (twT k L A l S₀) (twT k L A l S₁)
      (algebraMap L _ (algebraMap k L c)) = algebraMap L (twT k L A l S₁) (algebraMap k L c) :=
    fun c => by rw [ham]; exact (inc l hS).commutes _
  have hf' : ∀ s y, algebraMap (twT k L A l S₀) (twT k L A l S₁) (f s y) =
      s (algebraMap (twT k L A l S₀) (twT k L A l S₁) y) := fun s y => by
    rw [ham, ham]; exact res_apply l hS (hf s) y
  have hab : ∀ (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀), Above k L A l W₁ W₀ ↔
      W₁.1.comap (algebraMap (twT k L A l S₀) (twT k L A l S₁)) = W₀.1 := fun W₁ W₀ => by
    rw [above_iff l hS]
    constructor
    · intro H; ext y; rw [ValuationSubring.mem_comap, ham]; exact H y
    · intro H y; rw [← H, ValuationSubring.mem_comap, ham]
  refine ⟨fun W₀ => ?_, fun W₁ => ?_, fun W₁ W₀ hA => ?_⟩
  · obtain ⟨V, hV⟩ := exists_over (F' := twT k L A l S₁) W₀.1
    have hy : ∀ y, algebraMap (twT k L A l S₀) (twT k L A l S₁) y ∈ V ↔ y ∈ W₀.1 := fun y => by
      rw [← hV, ValuationSubring.mem_comap]
    refine ⟨⟨V, fun h => W₀.2.1 ?_, fun c => ?_⟩, (hab _ _).2 hV⟩
    · rw [← hV, h]; ext x; simp
    · rw [← hk]; exact (hy _).2 (W₀.2.2 c)
  · refine ⟨⟨W₁.1.comap (algebraMap (twT k L A l S₀) (twT k L A l S₁)),
      comap_ne_top_of_isAlgebraic₂ W₁.1 W₁.2.1, fun c => ?_⟩, (hab _ _).2 rfl⟩
    rw [ValuationSubring.mem_comap, hk]; exact W₁.2.2 c
  · have hW := (hab W₁ W₀).1 hA
    apply le_antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      exact StabilizerLifting.into f hf' W₁.1 W₀.1 hW σ hσ
    · intro ta hta
      obtain ⟨s, hs, rfl⟩ := StabilizerLifting.lift f hf' W₁.1 W₀.1 hW ta hta
      exact Subgroup.mem_map.2 ⟨s, hs, rfl⟩

theorem stab_holds : RestrictionMapsStabilizers :=
  fun _ _ _ _ _ _ _ _ _ S₀ S₁ _ hS f hf => stab _ S₀ S₁ hS f hf

end RestrictionStabilizerProof
end G
end PadicSections
