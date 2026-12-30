import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.SectionExtension

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
open AbsoluteGrothendieck.InertiaProjectiveLifting

variable (p : ℕ) [hp : Fact p.Prime]

theorem secondCohomologyVanishing_holds : H2VanishingOfH1AndNorms p := by
  intro Γ A _ _ _ _ hP hH1 hNm c hc
  have : Fact (IsMulTwoCocycle c) := ⟨hc⟩
  have key : ∀ n : ℕ, ∀ Q : Subgroup Γ, Nat.card Q = n → ∃ S : Γ → w34h9_E c,
      (∀ g ∈ Q, (S g).snd = g) ∧ ∀ g ∈ Q, ∀ h ∈ Q, S (g * h) = S g * S h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q hQn
      by_cases hQ : Q = ⊥
      · refine ⟨fun _ => 1, ?_, ?_⟩
        · intro g hg
          rw [hQ, Subgroup.mem_bot] at hg
          subst hg; rfl
        · intro g _ h _
          simp
      · obtain ⟨N, hle, hN, hidx, hlt⟩ := exists_normal_relIndex_eq_of_isPGroup hP Q hQ
        obtain ⟨T, hT1, hT2⟩ := ih _ (hQn ▸ hlt) N rfl
        obtain ⟨σ, hσ, hσn⟩ : ∃ σ ∈ Q, σ ∉ N := by
          by_contra h
          have hQN : Q ≤ N := fun g hg => by
            by_contra hg'
            exact h ⟨g, hg, hg'⟩
          have h1 := Subgroup.relIndex_eq_one.2 hQN
          rw [hidx] at h1
          exact hp.out.one_lt.ne' h1
        exact partialSection_extends hH1 hNm hle hN hidx hσ hσn T hT1 hT2
  obtain ⟨S, hS1, hS2⟩ := key _ ⊤ rfl
  obtain ⟨f, hf⟩ := exists_coboundary_of_hom_section ⊤ S hS1 hS2
  exact ⟨f, fun g h => hf g trivial h trivial⟩

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
