import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function
theorem q4_top {p : ℕ} [Fact p.Prime] {G E M : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (C : Cy p G E) {g : G → End ℚ_[p] M} (fu : C.AttainsHomBound g) (N : Submodule ℚ_[p] M) (st : ∀ σ ∈ C.H, ∀ x ∈ N, g σ x ∈ N)
    (z : ∀ j ∈ C.EquivariantMaps₂ g, (∀ x ∈ N, j x = 0) → j = 0) : N = ⊤ := by
  classical
  obtain ⟨bj, j, hj, li⟩ := fu
  let g' : G → End ℚ_[p] N := fun σ => if h : σ ∈ C.H then (g σ).restrict (st σ h) else 0
  have hg : ∀ σ ∈ C.H, ∀ x, (g' σ x).1 = g σ x := fun σ h x => by simp only [g', dif_pos h]; rfl
  have := C.rb N g' _ (fun i => j i ∘ₗ N.subtype) (fun σ h => ⟨?_, fun i => ?_⟩) ?_
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm N.finrank_le (by omega))
  · have i : Injective (g' σ) := fun x y e => Subtype.ext ((bj σ h).1 (by rw [← hg σ h, ← hg σ h, e]))
    exact ⟨i, LinearMap.injective_iff_surjective.1 i⟩
  · ext x
    have := LinearMap.congr_fun (hj i σ h) x
    simpa [hg σ h] using this
  · rw [Fintype.linearIndependent_iff] at li ⊢
    refine fun c hc => li c (z _ (fun σ h => ?_) fun x hx => ?_)
    · ext x
      have := fun i => LinearMap.congr_fun (hj i σ h) x
      simp only [LinearMap.comp_apply] at this
      simp [this]
    · simpa using LinearMap.congr_fun hc ⟨x, hx⟩
end ProPGrothendieck.AbsoluteGenusZero.N
