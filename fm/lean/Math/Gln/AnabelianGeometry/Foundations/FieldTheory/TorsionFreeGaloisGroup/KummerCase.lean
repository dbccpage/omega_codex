import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.FixedRootsOfUnity

namespace PadicSections
namespace G

open Finset

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem not_Kummer (p : ℕ) [hp : Fact p.Prime] [CharP A p] [IsAlgClosed A] {q : ℕ}
    (hqp : q.Prime) (hne : q ≠ p) (σ : A ≃ₐ[E] A) (hσ : orderOf σ = q) : False := by
  have hq : σ ^ q = 1 := hσ ▸ pow_orderOf_eq_one σ
  have : NeZero (q : A) := ⟨fun h => by
    rw [CharP.cast_eq_zero_iff A p] at h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hqp).1 h).symm⟩
  have : NeZero q := ⟨hqp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A q
  have hζf := map_primitiveRoot_eq_self_of_pow_eq_one hqp hq hζ
  set w := ζ ^ (q - 1) with hw
  have hwf : σ w = w := by rw [hw, map_pow, hζf]
  have hwq : w ^ q = 1 := by rw [hw, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hwζ : w * ζ = 1 := by
    rw [hw, ← pow_succ, Nat.sub_add_cancel hqp.one_lt.le, hζ.pow_eq_one]
  obtain ⟨x0, hx0⟩ : ∃ x0 : A, WeightedCyclicResolvent σ q w x0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := dedekind_independence_pow_algEquiv hσ (fun j => w ^ j) (fun x => hcon x) 0 hqp.pos
    simp at this
  set α := WeightedCyclicResolvent σ q w x0 with hαd
  have e1 := weightedCyclicResolvent_fix hq hwf hwq x0
  rw [← hαd] at e1
  have hα : σ α = ζ * α := by linear_combination ζ * e1 - σ α * hwζ
  have hαj : ∀ j : ℕ, (σ ^ j) α = ζ ^ j * α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [algEquiv_pow_succ_apply, ih, map_mul, map_pow, hζf, hα, pow_succ]; ring
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hqp.pos
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hqp.ne_zero] at hβ
    exact hx0 hβ.symm
  set n := CyclicPowerNorm σ q β with hnd
  have hnf : σ n = n := cyclicPowerNorm_fix hq β
  have hnq : n ^ q = (∏ j ∈ range q, ζ ^ j) * α ^ q := by
    rw [hnd, ← cyclicPowerNorm_pow, hβ]
    unfold CyclicPowerNorm
    simp_rw [hαj]
    rw [prod_mul_distrib, prod_const, card_range]
  have hn0 : n ≠ 0 := by
    rw [hnd]
    unfold CyclicPowerNorm
    exact prod_ne_zero_iff.2 fun j _ => (map_ne_zero (σ ^ j)).2 hβ0
  set r := α / n with hr
  have hr0 : r ≠ 0 := div_ne_zero hx0 hn0
  have hsr : σ r = ζ * r := by rw [hr, map_div₀, hα, hnf, mul_div_assoc]
  have hfix : σ r = r := by
    rcases hqp.eq_two_or_odd' with h2 | hodd
    · subst h2
      have hm1 : ζ = -1 := hζ.eq_neg_one_of_two_right
      have hP : (∏ j ∈ range 2, ζ ^ j) = -1 := by simp [prod_range_succ, hm1]
      rw [hP] at hnq
      have hr2 : r ^ 2 = -1 := by
        rw [hr, div_pow, hnq]
        field_simp
      exact i_fix p hq hr2
    · obtain ⟨m, hm⟩ := hodd
      have hS : ∑ j ∈ range q, j = q * m := by
        have h := sum_range_id_mul_two q
        have : q - 1 = 2 * m := by omega
        rw [this] at h
        apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
        rw [h]
        ring
      have hP : (∏ j ∈ range q, ζ ^ j) = 1 := by
        rw [prod_pow_eq_pow_sum, hS, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hP, one_mul] at hnq
      have hrq : r ^ q = 1 := by
        rw [hr, div_pow, hnq, div_self (pow_ne_zero _ hx0)]
      exact map_rootOfUnity_eq_self_of_primitiveRoot hζ hζf hrq
  have : (ζ - 1) * r = 0 := by linear_combination hsr.symm.trans hfix
  rcases mul_eq_zero.1 this with h | h
  · exact hζ.ne_one hqp.one_lt (sub_eq_zero.1 h)
  · exact hr0 h

end G
end PadicSections
