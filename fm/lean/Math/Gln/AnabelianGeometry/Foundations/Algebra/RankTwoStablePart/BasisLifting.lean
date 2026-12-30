import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {R F M M1 : Type} [CommRing R] [CommRing F] [AddCommGroup M] [Module R M]
  [AddCommGroup M1] [Module F M1]

theorem linearIndependent_and_span_of_reduction (P : R) (κ : ℕ) (hPk : P ^ κ = 0) (red : R →+* F) (hred : Function.Surjective red)
    (hP0 : red P = 0) (hker : ∀ r, red r = 0 → ∃ s, r = P * s)
    (π : M →+ M1) (hπs : ∀ (r : R) (x : M), π (r • x) = red r • π x)
    (hπk : ∀ x, π x = 0 → ∃ y, x = P • y)
    (hann : ∀ i ≤ κ, ∀ m : M, P ^ i • m = 0 → ∃ m', m = P ^ (κ - i) • m')
    (v : Fin 2 → M) (hspan : ∀ y : M1, ∃ f : Fin 2 → F, y = ∑ i, f i • π (v i))
    (hind : ∀ f : Fin 2 → F, ∑ i, f i • π (v i) = 0 → ∀ i, f i = 0) :
    LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ := by
  have hπsum : ∀ r : Fin 2 → R, π (∑ i, r i • v i) = ∑ i, red (r i) • π (v i) := by
    intro r; rw [map_sum]; simp only [hπs]
  constructor
  · rw [Fintype.linearIndependent_iff]
    have key : ∀ k ≤ κ, ∀ r : Fin 2 → R, ∑ i, r i • v i = 0 → ∀ i, ∃ s, r i = P ^ k * s := by
      intro k
      induction k with
      | zero => intro _ r _ i; exact ⟨r i, by simp⟩
      | succ k ih =>
        intro hk r hr
        choose s hs using ih (by omega) r hr
        have h1 : P ^ k • ∑ i, s i • v i = 0 := by
          rw [Finset.smul_sum]; simp only [smul_smul, ← hs]; exact hr
        obtain ⟨m', hm'⟩ := hann k (by omega) _ h1
        have h2 : ∑ i, red (s i) • π (v i) = 0 := by
          rw [← hπsum, hm', hπs, map_pow, hP0, zero_pow (by omega), zero_smul]
        have h3 := hind _ h2
        intro i
        obtain ⟨t, ht⟩ := hker _ (h3 i)
        exact ⟨t, by rw [hs i, ht, pow_succ, mul_assoc]⟩
    intro g hg i
    obtain ⟨s, hs⟩ := key κ le_rfl g hg i
    rw [hs, hPk, zero_mul]
  · rw [eq_top_iff]
    have key : ∀ k : ℕ, ∀ x : M, ∃ r : Fin 2 → R, ∃ m : M, x = ∑ i, r i • v i + P ^ k • m := by
      intro k
      induction k with
      | zero => intro x; exact ⟨0, x, by simp⟩
      | succ k ih =>
        intro x
        obtain ⟨r, m, hm⟩ := ih x
        obtain ⟨f, hf⟩ := hspan (π m)
        choose r' hr' using fun i => hred (f i)
        have h0 : π (m - ∑ i, r' i • v i) = 0 := by
          rw [map_sub, hπsum, hf]; simp [hr']
        obtain ⟨m'', hm''⟩ := hπk _ h0
        refine ⟨fun i => r i + P ^ k * r' i, m'', ?_⟩
        rw [hm]
        have : m = ∑ i, r' i • v i + P • m'' := by rw [← hm'']; abel
        rw [this, smul_add, smul_smul, ← pow_succ, Finset.smul_sum]
        simp only [smul_smul, add_smul, Finset.sum_add_distrib]
        abel
    intro x _
    obtain ⟨r, m, hm⟩ := key κ x
    rw [hm, hPk, zero_smul, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Hzk
end G
end PadicSections
