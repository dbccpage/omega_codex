import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_eq_one_of_pow_eq_one₂ {x : ℂ_[p]} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ^ n = 1 := by rw [← norm_pow, hx, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).1 h1

theorem norm_pow_sub_one_le_norm_sub_one₄ {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have hs : ‖∑ i ∈ Finset.range k, x ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
  calc ‖∑ i ∈ Finset.range k, x ^ i‖ * ‖x - 1‖ ≤ 1 * ‖x - 1‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = ‖x - 1‖ := one_mul _

theorem norm_sub_one_eq_of_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) {ζ μ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ n)
    (hμ : IsPrimitiveRoot μ n) : ‖μ - 1‖ = ‖ζ - 1‖ := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨k, -, hk⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  apply le_antisymm
  · rw [← hi]; exact norm_pow_sub_one_le_norm_sub_one₄ (norm_eq_one_of_pow_eq_one₂ hn hζ.pow_eq_one).le i
  · rw [← hk]; exact norm_pow_sub_one_le_norm_sub_one₄ (norm_eq_one_of_pow_eq_one₂ hn hμ.pow_eq_one).le k

variable (p) in
theorem normRootOfUnitySubOne_holds : normRootOfUnitySubOne p := by
  intro m hm ζ hζ
  have hn : p ^ m ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hprod : ∏ μ ∈ primitiveRoots (p ^ m) ℂ_[p], (1 - μ) = (p : ℂ_[p]) := by
    have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at h
    simpa using h.symm
  have hnorm := congrArg norm hprod
  rw [norm_prod, padicComplex_norm_prime₄] at hnorm
  rw [← hnorm, ← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun μ hμ => ?_)
  rw [norm_sub_rev (1 : ℂ_[p]) μ]
  exact (norm_sub_one_eq_of_isPrimitiveRoot hn hζ ((mem_primitiveRoots (Nat.pos_of_ne_zero hn)).1 hμ)).symm

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
