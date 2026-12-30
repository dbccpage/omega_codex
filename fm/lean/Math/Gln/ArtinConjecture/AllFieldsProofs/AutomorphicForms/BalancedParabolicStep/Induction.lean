import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.InductionStatements
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinAllFieldsLemmas.BalancedParabolicStep

theorem properSteps_eq {a b : ℕ} {σ : Finset ℕ} (ha : a ∈ σ)
    (hmin : ∀ x ∈ σ, 0 < x → x < a + b → a ≤ x) :
    ArtinAllFieldsProofs.P3_11.stp (a + b) σ =
      ArtinAllFieldsProofs.P3_11.stp (a + b) (insert a (((σ.filter (a < ·)).image (· - a)).image (a + ·))) := by
  unfold ArtinAllFieldsProofs.P3_11.stp
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hx, h0, h1⟩
    refine ⟨?_, h0, h1⟩
    rcases Nat.lt_or_ge a x with h2 | h2
    · exact .inr ⟨x - a, ⟨x, ⟨hx, h2⟩, rfl⟩, by omega⟩
    · exact .inl (le_antisymm h2 (hmin x hx h0 h1))
  · rintro ⟨hx | ⟨y, ⟨z, ⟨hz, haz⟩, rfl⟩, rfl⟩, h0, h1⟩
    · exact ⟨hx ▸ ha, h0, h1⟩
    · refine ⟨?_, h0, h1⟩
      rwa [show a + (z - a) = z by omega]

theorem maximalParabolic_zero (R : Type) [CommRing R] (N : ℕ) : AutomorphicCohomology.parJ R N 0 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> simp at h

theorem maximalParabolic_eq_top_of_le (R : Type) [CommRing R] {N j : ℕ} (hj : N ≤ j) : AutomorphicCohomology.parJ R N j = ⊤ := by
  have e : ∀ x : Fin N, decide (j ≤ x.val) = false := fun x => by
    have := x.2
    simp; omega
  refine eq_top_iff.2 fun g _ => ⟨fun x y h => ?_, fun x y h => ?_⟩ <;> simp [e] at h

theorem flagParabolic_eq_proper (R : Type) [CommRing R] {a b : ℕ} {σ : Finset ℕ} (ha : a ∈ σ)
    (hmin : ∀ x ∈ σ, 0 < x → x < a + b → a ≤ x) :
    AutomorphicCohomology.standardParabolic R (a + b) σ = AutomorphicCohomology.standardParabolic R (a + b) (insert a (((σ.filter (a < ·)).image (· - a)).image (a + ·))) := by
  refine le_antisymm (le_iInf₂ fun j hj => iInf₂_le j ?_) (le_iInf₂ fun j hj => ?_)
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hj
    rcases hj with rfl | ⟨y, ⟨x, ⟨hx, hax⟩, rfl⟩, rfl⟩
    · exact ha
    · rwa [show a + (x - a) = x by omega]
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [maximalParabolic_zero]; exact le_top
    rcases Nat.lt_or_ge j (a + b) with h1 | h1
    · refine iInf₂_le j ?_
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
      rcases Nat.lt_or_ge a j with h2 | h2
      · exact .inr ⟨j - a, ⟨j, ⟨hj, h2⟩, rfl⟩, by omega⟩
      · exact .inl (le_antisymm h2 (hmin j hj h0 h1))
    · rw [maximalParabolic_eq_top_of_le R h1]; exact le_top

theorem step_of (hB : ArtinAllFieldsProofs.P3_11.BalancedParabolicStepStatement) (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ)
    (IH : ∀ N' < N, 0 < N' → ∀ σ : Finset ℕ, ArtinAllFieldsProofs.P3_11.BalancedEigensystemUpperBound E N' σ) (σ : Finset ℕ)
    (hσ : ∃ j ∈ σ, 0 < j ∧ j < N) : ArtinAllFieldsProofs.P3_11.BalancedEigensystemUpperBound E N σ := by
  obtain ⟨a, haσ, ha0, haN, hmin⟩ : ∃ a ∈ σ, 0 < a ∧ a < N ∧ ∀ x ∈ σ, 0 < x → x < N → a ≤ x := by
    have hne : (σ.filter fun x => 0 < x ∧ x < N).Nonempty := by
      obtain ⟨j, hj, h0, h1⟩ := hσ
      exact ⟨j, Finset.mem_filter.2 ⟨hj, h0, h1⟩⟩
    have h := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at h
    exact ⟨_, h.1, h.2.1, h.2.2, fun x h1 h2 h3 => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h1, h2, h3⟩)⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + b := ⟨N - a, by omega⟩
  have hb : 0 < b := by omega
  have key := hB E a b ha0 hb (IH a (by omega) ha0 ∅) _
    (IH b (by omega) hb ((σ.filter (a < ·)).image (· - a)))
  intro S m act l W θ k w hm hsph hW hbal hnd
  rw [properSteps_eq haσ hmin]
  rw [flagParabolic_eq_proper E haσ hmin] at hnd
  exact key S m act l W θ k w hm hsph hW hbal hnd

end ArtinAllFieldsLemmas.BalancedParabolicStep

theorem ArtinAllFieldsProofs.P3_11.balancedStepOfParabolic_holds : ArtinAllFieldsProofs.P3_11.BalancedStepOfParabolic := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedStepOfParabolic
  intro hB E _ _ N IH σ hσ
  exact ArtinAllFieldsLemmas.BalancedParabolicStep.step_of hB E N IH σ hσ
