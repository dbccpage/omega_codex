import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.BaseField
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_prime_choose_le_norm_prime {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) : ‖((p.choose k : ℕ) : K)‖ ≤ ‖(p : K)‖ := by
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_self hk0 hkp
  rw [hq, Nat.cast_mul, norm_mul]
  calc ‖(p : K)‖ * ‖(q : K)‖ ≤ ‖(p : K)‖ * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K q) (norm_nonneg _)
    _ = ‖(p : K)‖ := mul_one _

theorem norm_add_pow_prime_sub_sub_le {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a + b) ^ p - a ^ p - b ^ p‖ ≤ ‖(p : K)‖ * (‖a‖ * ‖b‖) := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have key : (a + b) ^ p - a ^ p - b ^ p =
      ∑ i ∈ Finset.range (n + 1), a ^ (i + 1) * b ^ (p - (i + 1)) * (p.choose (i + 1) : K) := by
    rw [add_pow, hn, Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro i hi
  have hi' : i + 1 < p := by rw [Finset.mem_range] at hi; omega
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖a‖ ^ (i + 1) ≤ ‖a‖ := pow_le_of_le_one (norm_nonneg _) ha (by omega)
  have h2 : ‖b‖ ^ (p - (i + 1)) ≤ ‖b‖ := pow_le_of_le_one (norm_nonneg _) hb (by omega)
  have h3 := norm_prime_choose_le_norm_prime (K := K) (p := p) (by omega : i + 1 ≠ 0) hi'
  calc ‖a‖ ^ (i + 1) * ‖b‖ ^ (p - (i + 1)) * ‖((p.choose (i + 1) : ℕ) : K)‖
      ≤ ‖a‖ * ‖b‖ * ‖(p : K)‖ :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_pow_sub_pow_le_norm_sub₃ {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (pow_le_one₀ (norm_nonneg _) hy))
  calc _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

theorem frobenius_norm_sub_lt_one_of_norm_pow_prime_sub_lt_one (h2 : p ≠ 2) (hpn : ‖(p : K)‖ < 1) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x ^ p - y ^ p‖ < 1) : ‖x - y‖ < 1 := by
  have hy' : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  have hb := norm_add_pow_prime_sub_sub_le (p := p) hx hy'
  have hodd : (-y) ^ p = - y ^ p := Odd.neg_pow (odd_p h2) y
  rw [hodd, ← sub_eq_add_neg] at hb
  have hM : ‖(x - y) ^ p - x ^ p - -y ^ p‖ < 1 := hb.trans_lt (by
      calc ‖(p : K)‖ * (‖x‖ * ‖-y‖) ≤ ‖(p : K)‖ * 1 :=
            mul_le_mul_of_nonneg_left (mul_le_one₀ hx (norm_nonneg _) hy') (norm_nonneg _)
        _ < 1 := by rwa [mul_one])
  have e : (x - y) ^ p = ((x - y) ^ p - x ^ p - -y ^ p) + (x ^ p - y ^ p) := by ring
  have h3 : ‖(x - y) ^ p‖ < 1 := by
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hM h)
  rw [norm_pow] at h3
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h3

variable (K) in
def unitBallResidueSetoid : Setoid (Metric.closedBall (0 : K) 1) where
  r x y := ‖(x : K) - y‖ < 1
  iseqv := ⟨fun x => by simp, fun h => by rwa [norm_sub_rev], fun {x y z} h h' => by
    calc ‖(x : K) - z‖ = ‖((x : K) - y) + ((y : K) - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h h'⟩

theorem finite_quotient_unitBallResidueSetoid (hc : IsCompact (Metric.closedBall (0 : K) 1)) : Finite (Quotient (unitBallResidueSetoid K)) := by
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x : Metric.closedBall (0 : K) 1 => Metric.ball (x : K) 1)
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self one_pos⟩)
  have hs : Function.Surjective (fun i : t => Quotient.mk (unitBallResidueSetoid K) i.1) := by
    intro q
    induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht y.2)
      refine ⟨⟨i, hi⟩, Quotient.sound ?_⟩
      show ‖(i : K) - y‖ < 1
      rw [Metric.mem_ball, dist_eq_norm] at hyi; rwa [norm_sub_rev]
  exact Finite.of_surjective _ hs

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
