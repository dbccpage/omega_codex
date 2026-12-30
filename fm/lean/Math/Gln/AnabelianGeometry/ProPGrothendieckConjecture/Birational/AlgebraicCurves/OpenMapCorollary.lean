import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem towerImagesCountable_of (w : W0) : TowerImagesCountable := fun X => by
  obtain ⟨g, -, c, -⟩ := w X
  obtain ⟨S, hS⟩ := X.fg
  have k : ∀ φ ψ : X.A, (∀ x : S, φ x = ψ x) → φ '' X.T ⊆ ψ '' X.T := by
    rintro φ ψ h _ ⟨z, m, rfl⟩
    have f : ∀ y ∈ adjoin X.L (S : Set X.Ω), φ y = ψ y := fun y m => by
      induction m using adjoin_induction with
      | mem y m => exact h ⟨y, m⟩
      | algebraMap a => exact (φ.commutes (algebraMap _ X.kb a)).trans (ψ.commutes (algebraMap _ X.kb a)).symm
      | add _ _ _ _ a b => rw [map_add, map_add, a, b]
      | inv _ _ a => rw [map_inv₀, map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]
    let e : X.Ω ≃ₐ[X.F] X.Ω := AlgEquiv.ofRingEquiv (f := (φ.trans ψ.symm).toRingEquiv) fun y => ψ.symm_apply_eq.2 (f y (hS.ge y.2))
    exact ⟨_, (e.restrictNormal X.T ⟨z, m⟩).2, (congrArg ψ (e.restrictNormal_commutes X.T ⟨z, m⟩)).trans (ψ.apply_symm_apply _)⟩
  refine (Set.countable_range fun v : S → X.Ω => ⋃ φ : X.A, ⋃ _ : ∀ x : S, φ x = v x, φ '' X.T).mono ?_
  rintro _ ⟨ψ, rfl⟩
  exact ⟨fun x => ψ x, (Set.iUnion₂_subset fun φ => k φ ψ).antisymm (Set.subset_iUnion₂_of_subset ψ (fun _ => rfl) le_rfl)⟩
end ProPGrothendieck.Birational₂
