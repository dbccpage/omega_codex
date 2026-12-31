import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.PadicNormLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CyclotomicTowerEstimates.LiftingTheExponent

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset
variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem lifting_the_exponent_norm_pow_prime_pow_sub_one_atEveryPrime (hp2 : 2 ≤ p) {u : ℤ_[p]} {n : ℕ} (hn : 2 ≤ n)
    (hu : ‖u - 1‖ = (p : ℝ) ^ (-(n : ℤ))) (k : ℕ) :
    ‖u ^ (p ^ k) - 1‖ = (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) := by
  rw [AbsoluteGrothendieck.Q2.lifting_the_exponent_norm_pow_prime_pow_sub_one₂ u (hu.trans_le (AbsoluteGrothendieck.Q2.prime_zpow_neg_le_inv_prime_sq hn)), hu, PadicInt.norm_p_pow, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
  congr 1; push_cast; ring

theorem inv_prime_le_norm_primitiveRoot_sub_one_atEveryPrime (hp2 : 2 ≤ p) {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p) :
    (p : ℝ)⁻¹ ≤ ‖ξ - 1‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq0 : 0 < (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hξ1 : ‖ξ‖ = 1 := norm_rootOfUnity_eq_one hp.out.pos hξ.pow_eq_one
  have hprod : ∏ μ ∈ primitiveRoots p ℂ_[p], (1 - μ) = (p : ℂ_[p]) := by
    have h1 := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hξ)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at h1
    simpa using h1.symm
  have hle : ∀ μ ∈ primitiveRoots p ℂ_[p], ‖1 - μ‖ ≤ ‖ξ - 1‖ := by
    intro μ hμ
    have hμp : μ ^ p = 1 := (isPrimitiveRoot_of_mem_primitiveRoots hμ).pow_eq_one
    have : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hμp
    rw [← mul_neg_geom_sum, norm_mul, norm_sub_rev]
    have hs : ‖∑ k ∈ range i, ξ ^ k‖ ≤ 1 := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro k _
      rw [norm_pow, hξ1, one_pow]
    calc ‖ξ - 1‖ * ‖∑ k ∈ range i, ξ ^ k‖ ≤ ‖ξ - 1‖ * 1 := by gcongr
      _ = ‖ξ - 1‖ := mul_one _
  have hcard : (primitiveRoots p ℂ_[p]).card = p - 1 := by
    rw [hξ.card_primitiveRoots, Nat.totient_prime hp.out]
  have key : (p : ℝ)⁻¹ ≤ ‖ξ - 1‖ ^ (p - 1) := by
    rw [← padicComplex_norm_prime₄, ← hprod, norm_prod, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
  have ha1 : ‖ξ - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [hξ1, norm_neg, norm_one, max_self]
  exact key.trans (pow_le_of_le_one (norm_nonneg _) ha1 (Nat.sub_ne_zero_of_lt hp.out.one_lt))

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
