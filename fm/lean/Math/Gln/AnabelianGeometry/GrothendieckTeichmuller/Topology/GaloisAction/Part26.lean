import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem exists_conjugate_mem_adjoin {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (τ : ℂ ≃+* ℂ)
    (t : X ≃ X') (s : Set C(X, ℂ)) (s' : Set C(X', ℂ))
    (h : ∀ f ∈ s, ∃ f' ∈ Algebra.adjoin ℂ s', ∀ x, f' (t x) = τ (f x)) :
    ∀ f ∈ Algebra.adjoin ℂ s, ∃ f' ∈ Algebra.adjoin ℂ s', ∀ x, f' (t x) = τ (f x) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap c =>
    exact ⟨algebraMap ℂ _ (τ c), Subalgebra.algebraMap_mem _ _, fun x => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨g', hg', eg⟩ := ihg
    exact ⟨f' + g', add_mem hf' hg', fun x => by simp [ef, eg]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨g', hg', eg⟩ := ihg
    exact ⟨f' * g', mul_mem hf' hg', fun x => by simp [ef, eg]⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
