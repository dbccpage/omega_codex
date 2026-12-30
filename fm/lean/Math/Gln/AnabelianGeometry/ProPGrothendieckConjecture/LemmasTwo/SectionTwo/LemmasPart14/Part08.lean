import Mathlib

namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Polynomial
theorem eq_zero_of_sum_mul_rootOfUnity_pow_eq_zero {p : ℕ} [hp : Fact p.Prime] {a : ZMod (p ^ 1) → ℂ_[p]} (z : ∀ η : ℂ_[p], η ^ p ^ 1 = 1 → ∑ i, a i * η ^ i.val = 0) (i : ZMod (p ^ 1)) : a i = 0 := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ 1)
  have := congrArg (coeff · i.val) (eq_zero_of_degree_lt_of_eval_finset_eq_zero (f := ∑ i, monomial i.val (a i)) (nthRootsFinset (p ^ 1) 1) (by
    rw [h.card_nthRootsFinset]
    exact (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => (degree_monomial_le ..).trans_lt (Nat.cast_lt.2 (ZMod.val_lt i))))
    fun η m => by simpa only [eval_finsetSum, eval_monomial] using z η ((mem_nthRootsFinset (NeZero.pos _) 1).1 m))
  simpa only [finsetSum_coeff, coeff_monomial, (ZMod.val_injective _).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, coeff_zero] using this
theorem fixes_roots_of_pow_fixes_roots {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Field Q] (σ : RingAut Q) (μ : ∀ (m : ℕ) (w : Q), w ^ p ^ m = 1 → σ w = w) {b : ℕ} (b0 : b ≠ 0) {t : Q} (t0 : t ≠ 0) (ht : σ t = t)
    (h : ∀ j : ℕ, ∃ ρ : Q, ρ ^ p ^ j = t ∧ (σ ^ b) ρ = ρ) (m : ℕ) (w : Q) (hw : w ^ p ^ m = t) : σ w = w := by
  obtain ⟨ρ, r, e⟩ := h (b + m)
  have r0 : ρ ≠ 0 := ne_zero_pow (pow_ne_zero _ hp.1.ne_zero) (r ▸ t0)
  obtain ⟨ξ, x⟩ : ∃ ξ, σ ρ = ξ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ r0).symm⟩
  have x1 : ξ ^ p ^ (b + m) = 1 := mul_right_cancel₀ t0 (by rw [one_mul]; nth_rw 1 [← r]; rw [← mul_pow, ← x, ← map_pow, r, ht])
  have k (n : ℕ) : (σ ^ n) ρ = ξ ^ n * ρ := by
    induction n with
    | zero => simp
    | succ n I => rw [pow_succ', pow_succ, mul_assoc, ← x, ← μ _ _ x1, ← map_pow, ← map_mul, ← I]; rfl
  obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one x1)
  have l := Nat.le_of_dvd b0.bot_lt (o ▸ orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ r0 ((k b).symm.trans (e.trans (one_mul ρ).symm))))
  have x2 : ξ ^ p ^ b = 1 := orderOf_dvd_iff_pow_eq_one.1 (o ▸ pow_dvd_pow p ((Nat.lt_pow_self hp.1.one_lt).le.trans l))
  have := μ m (w / ρ ^ p ^ b) (by rw [div_pow, ← pow_mul, ← pow_add, hw, r, div_self t0])
  rwa [map_div₀, map_pow, x, mul_pow, x2, one_mul, div_left_inj' (pow_ne_zero _ r0)] at this
theorem exists_pow_mem_nhds_one_of_profinite {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {U : Set G} (hU : U ∈ nhds (1 : G)) (g : G) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ U := by
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  exact ⟨N.toSubgroup.index, Subgroup.index_ne_zero_of_finite, interior_subset (h (N.toSubgroup.pow_index_mem g))⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
