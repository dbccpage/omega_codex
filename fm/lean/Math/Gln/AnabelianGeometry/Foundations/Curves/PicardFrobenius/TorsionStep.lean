import Mathlib

noncomputable section
open Classical Polynomial

namespace PadicSections.G.LocalCurveModels

theorem aeval_eq_zero_on_prime_power_torsion {G : Type} [AddCommGroup G] (π e : G →+ G) (p N : ℕ) (ka : ℤ) (r : ℕ) (c μ : Polynomial ℤ)
    (hN : N ≠ 0) (hp : p ≠ 0)
    (hcomm : ∀ x, e (π x) = π (e x))
    (hee : ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → e (e t) = N • e t)
    (hB2 : ∃ C : ℕ, ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → ∃ y, (∃ m : ℕ, p ^ m • y = 0) ∧
      p ^ C • e t = π y - ka • y)
    (hdiv : ∀ (t : G) (k : ℕ), k ≠ 0 → (∃ m : ℕ, p ^ m • t = 0) → ∃ t', (∃ m : ℕ, p ^ m • t' = 0) ∧ k • t' = t)
    (hμ : ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → aeval (π.toIntLinearMap : Module.End ℤ G) μ t = 0)
    (hμc : μ = (X - C ka) ^ r * c) :
    ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → aeval (π.toIntLinearMap : Module.End ℤ G) c (e t) = 0 := by
  obtain ⟨C0, hC⟩ := hB2
  set A : Module.End ℤ G := π.toIntLinearMap
  have hA : ∀ x, A x = π x := fun x => rfl
  have htor_e : ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → ∃ m : ℕ, p ^ m • e t = 0 := by
    rintro t ⟨m, hm⟩; exact ⟨m, by rw [← map_nsmul, hm, map_zero]⟩
  have hstep : ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → ∃ t', (∃ m : ℕ, p ^ m • t' = 0) ∧
      e t = π (e t') - ka • e t' := by
    intro t ht
    obtain ⟨t1, ht1, ht1e⟩ := hdiv t (p ^ C0 * N) (Nat.mul_ne_zero (pow_ne_zero _ hp) hN) ht
    obtain ⟨y, hy, hye⟩ := hC t1 ht1
    refine ⟨y, hy, ?_⟩
    have h1 : e t = p ^ C0 • (N • e t1) := by rw [← ht1e, map_nsmul, mul_comm, mul_nsmul]
    rw [h1, ← hee t1 ht1, ← map_nsmul, hye, map_sub, map_zsmul, hcomm]
  have hiter : ∀ k : ℕ, ∀ t : G, (∃ m : ℕ, p ^ m • t = 0) → ∃ t', (∃ m : ℕ, p ^ m • t' = 0) ∧
      e t = aeval A ((X - C ka) ^ k) (e t') := by
    intro k
    induction k with
    | zero => intro t ht; exact ⟨t, ht, by simp⟩
    | succ k ih =>
      intro t ht
      obtain ⟨t1, ht1, h1⟩ := ih t ht
      obtain ⟨t2, ht2, h2⟩ := hstep t1 ht1
      refine ⟨t2, ht2, ?_⟩
      rw [h1, h2, pow_succ, map_mul, Module.End.mul_apply]
      congr 1
      simp [hA]
  intro t ht
  obtain ⟨t', ht', he⟩ := hiter r t ht
  rw [he, ← Module.End.mul_apply, ← map_mul, mul_comm, ← hμc]
  obtain ⟨m, hm⟩ := htor_e t' ht'
  exact hμ _ ⟨m, hm⟩

end PadicSections.G.LocalCurveModels
