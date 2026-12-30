import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem schur (g : ℤ[X]) (hg : g.divX ≠ 0) :
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ g.eval n} := by
  by_cases hc : g.coeff 0 = 0
  · refine Nat.infinite_setOfPred_prime.mono fun p hp => ⟨hp, 0, ?_⟩
    rw [← coeff_zero_eq_eval_zero, hc]; exact dvd_zero _
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  set c := g.coeff 0
  set g₁ := g.divX
  set M : ℤ := (((N + 3).factorial : ℕ) : ℤ)
  have hM : 6 ≤ M := by
    have : 3 ≤ N + 3 := by omega
    have h6 : (3 : ℕ).factorial ≤ (N + 3).factorial := Nat.factorial_le this
    have : (3 : ℕ).factorial = 6 := rfl
    simp only [M]; omega
  have hcM : c * M ≠ 0 := mul_ne_zero hc (by omega)
  have hfin : Set.Finite {k : ℤ | g₁.eval (c * M * k) = 0} := by
    have h1 : Set.Finite ((fun k : ℤ => c * M * k) ⁻¹' (g₁.roots.toFinset : Set ℤ)) :=
      (g₁.roots.toFinset.finite_toSet).preimage (fun a _ b _ h => mul_left_cancel₀ hcM h)
    refine h1.subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    simp [Set.mem_preimage, Multiset.mem_toFinset, mem_roots hg, hk]
  obtain ⟨k, hk⟩ := (Set.infinite_univ (α := ℤ)).sdiff (hfin.union (Set.finite_singleton 0)) |>.nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    true_and, not_or] at hk
  set t := k * g₁.eval (c * M * k)
  have ht : t ≠ 0 := mul_ne_zero hk.2 hk.1
  set V := 1 + M * t
  have hgV : g.eval (c * M * k) = c * V := by
    have := congrArg (eval (c * M * k)) (divX_mul_X_add g)
    rw [eval_add, eval_mul, eval_X, eval_C] at this
    rw [← this]; simp only [V, t, g₁, c]; ring
  have hV1 : V.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.1 h with h | h
    · have : M * t = 0 := by simp only [V] at h; push_cast at h; omega
      rcases mul_eq_zero.1 this with h' | h' <;> omega
    · have h2 : M * t = -2 := by simp only [V] at h; push_cast at h; omega
      have : M ∣ 2 := ⟨-t, by linarith⟩
      have := Int.le_of_dvd (by norm_num) this
      omega
  obtain ⟨q, hq, hqV⟩ := Int.exists_prime_and_dvd hV1
  have hqn : q.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hq
  have hqV' : ((q.natAbs : ℕ) : ℤ) ∣ V := Int.natAbs_dvd.2 hqV
  have hmem : q.natAbs ∈ {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ g.eval n} :=
    ⟨hqn, c * M * k, by rw [hgV]; exact Dvd.dvd.mul_left hqV' c⟩
  have hle := hN hmem
  have hdM : ((q.natAbs : ℕ) : ℤ) ∣ M := by
    simp only [M]; exact_mod_cast Nat.dvd_factorial hqn.pos (by omega)
  have h1 : ((q.natAbs : ℕ) : ℤ) ∣ 1 := by
    have := dvd_sub hqV' (Dvd.dvd.mul_right hdM t)
    simpa [V] using this
  have := Int.eq_one_of_dvd_one (by positivity) h1
  have : q.natAbs = 1 := by exact_mod_cast this
  exact hqn.one_lt.ne' this

end ArtinGaloisProofs.SplitPrimesGaloisFields
