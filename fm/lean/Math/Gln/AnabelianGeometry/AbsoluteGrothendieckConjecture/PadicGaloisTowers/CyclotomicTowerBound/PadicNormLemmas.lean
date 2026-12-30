import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Basic
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Finset

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem three_le_of_prime_ne_two (hp2 : p ≠ 2) : 3 ≤ p := by
  have := hp.out.two_le
  omega

theorem prime_zpow_neg_succ (n : ℕ) :
    (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (p : ℝ)⁻¹ * (p : ℝ) ^ (-(n : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hp0, zpow_neg_one, mul_comm]

theorem lifting_the_exponent_norm_one_add_pow_prime (hp2 : p ≠ 2) {x : ℤ_[p]} {n : ℕ} (hn : 1 ≤ n)
    (hx : ‖x‖ = (p : ℝ) ^ (-(n : ℤ))) :
    ‖(1 + x) ^ p - 1‖ = (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hp3 := three_le_of_prime_ne_two hp2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq0 : 0 < (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hx0 : 0 < ‖x‖ := by rw [hx]; positivity
  have hxq : ‖x‖ ≤ (p : ℝ)⁻¹ := by
    rw [hx, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ hp1.le (by omega)
  have hx1 : ‖x‖ ≤ 1 := hxq.trans hq1.le
  have hexp : (1 + x) ^ p - 1 =
      (p : ℤ_[p]) * x + ∑ m ∈ range (p - 1), x ^ (m + 2) * (p.choose (m + 2) : ℤ_[p]) := by
    rw [add_comm, add_pow]
    have e : p + 1 = p - 1 + 1 + 1 := by omega
    rw [e, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
      Nat.choose_one_right]
    ring
  have hrest : ‖∑ m ∈ range (p - 1), x ^ (m + 2) * (p.choose (m + 2) : ℤ_[p])‖ ≤
      (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖x‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro m hm
    rw [Finset.mem_range] at hm
    rw [norm_mul, norm_pow]
    rcases Nat.lt_or_ge (m + 2) p with h | h
    · obtain ⟨k, hk⟩ := hp.out.dvd_choose_self (by omega : m + 2 ≠ 0) h
      rw [hk, Nat.cast_mul, norm_mul, PadicInt.norm_p]
      have h1 : ‖x‖ ^ (m + 2) ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hx1 (by omega)
      have h2 : ‖(k : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
      have h3 : ‖x‖ ^ 2 ≤ (p : ℝ)⁻¹ * ‖x‖ := by nlinarith
      calc ‖x‖ ^ (m + 2) * ((p : ℝ)⁻¹ * ‖(k : ℤ_[p])‖) ≤ ‖x‖ ^ 2 * ((p : ℝ)⁻¹ * 1) := by
            gcongr
        _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖x‖ := by nlinarith
    · have hm2 : m + 2 = p := by omega
      rw [hm2, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
      have h1 : ‖x‖ ^ p ≤ ‖x‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hx1 hp3
      have h3 : ‖x‖ ^ 2 ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by nlinarith
      calc ‖x‖ ^ p ≤ ‖x‖ ^ 3 := h1
        _ = ‖x‖ ^ 2 * ‖x‖ := by ring
        _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖x‖ := by gcongr
  have hpx : ‖(p : ℤ_[p]) * x‖ = (p : ℝ)⁻¹ * ‖x‖ := by rw [norm_mul, PadicInt.norm_p]
  have hlt : ‖∑ m ∈ range (p - 1), x ^ (m + 2) * (p.choose (m + 2) : ℤ_[p])‖ <
      ‖(p : ℤ_[p]) * x‖ := by
    rw [hpx]
    calc _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖x‖ := hrest
      _ < (p : ℝ)⁻¹ * ‖x‖ := by
        have := mul_lt_mul_of_pos_right hq1 (mul_pos hq0 hx0)
        nlinarith
  rw [hexp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hpx,
    prime_zpow_neg_succ, hx]

theorem lifting_the_exponent_norm_pow_prime_pow_sub_one (hp2 : p ≠ 2) {u : ℤ_[p]} {n : ℕ} (hn : 1 ≤ n)
    (hu : ‖u - 1‖ = (p : ℝ) ^ (-(n : ℤ))) (k : ℕ) :
    ‖u ^ (p ^ k) - 1‖ = (p : ℝ) ^ (-((n + k : ℕ) : ℤ)) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have h := lifting_the_exponent_norm_one_add_pow_prime hp2 (x := u ^ (p ^ k) - 1) (by omega : 1 ≤ n + k) ih
    have e : 1 + (u ^ (p ^ k) - 1) = u ^ (p ^ k) := by ring
    rw [e, ← pow_mul, ← pow_succ] at h
    rw [← add_assoc]
    exact h

theorem toZMod_one {u : ℤ_[p]} {k : ℕ} (h : ‖u - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))) :
    PadicInt.toZModPow k u = 1 := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero] at h
  exact h

theorem of_toZMod_one {u : ℤ_[p]} {k : ℕ} (h : PadicInt.toZModPow k u = 1) :
    ‖u - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, h, sub_self]

theorem norm_rootOfUnity_eq_one {ξ : ℂ_[p]} {k : ℕ} (hk : 0 < k) (h : ξ ^ k = 1) : ‖ξ‖ = 1 := by
  have : ‖ξ‖ ^ k = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 this

theorem prim_norm (hp2 : p ≠ 2) {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p) :
    (p : ℝ)⁻¹ < ‖ξ - 1‖ := by
  have hp3 := three_le_of_prime_ne_two hp2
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
  by_contra hcon
  have hcon := not_lt.1 hcon
  have h2 : ‖ξ - 1‖ ^ (p - 1) ≤ ‖ξ - 1‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg _) ha1 (by omega)
  have h3 : ‖ξ - 1‖ ^ 2 ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
    have := norm_nonneg (ξ - 1)
    nlinarith
  nlinarith

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundCyclotomicTower
