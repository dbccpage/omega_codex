import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.Reduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_natCast_eq_one_of_not_dvd_prime {l : ℕ} [Fact l.Prime] (m : ℕ) (hm : ¬ l ∣ m) : ‖(m : EllAdicAlgClosure l)‖ = 1 := by
  have hc : l.Coprime m := (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hm
  have h2 := PadicAlgCl.norm_extends (p := l) (m : ℚ_[l])
  rw [map_natCast] at h2
  rw [h2, Padic.norm_natCast_eq_one_iff]
  exact hc

theorem norm_pow_sub_one_le_norm_sub_one₅ {l : ℕ} [Fact l.Prime] (η : EllAdicAlgClosure l) (hη : ‖η - 1‖ < 1) (k : ℕ) :
    ‖η ^ k - 1‖ ≤ ‖η - 1‖ := by
  have hn : ‖η‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (show ‖η - 1‖ ≠ ‖(1 : EllAdicAlgClosure l)‖ by rw [norm_one]; exact hη.ne)
    rw [sub_add_cancel, norm_one] at h
    rw [h, max_eq_right hη.le]
  have hs : ‖∑ i ∈ Finset.range k, η ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => by rw [norm_pow, hn, one_pow])
  rw [← geom_sum_mul, norm_mul]
  calc ‖∑ i ∈ Finset.range k, η ^ i‖ * ‖η - 1‖ ≤ 1 * ‖η - 1‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = _ := one_mul _

theorem eq_one_of_pow_eq_one_of_not_dvd_of_norm_sub_one_lt {l : ℕ} [Fact l.Prime] (μ : EllAdicAlgClosure l) (m : ℕ) (hm0 : 0 < m) (hm : ¬ l ∣ m)
    (hμ : μ ^ m = 1) (h1 : ‖μ - 1‖ < 1) : μ = 1 := by
  by_contra hne
  have hsum : ∑ i ∈ Finset.range m, μ ^ i = 0 := by
    have := geom_sum_mul μ m
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
  have hdiff : ‖∑ i ∈ Finset.range m, (μ ^ i - 1)‖ < 1 := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.mpr hm0.ne') (fun i => μ ^ i - 1)
    exact lt_of_le_of_lt (hle.trans (norm_pow_sub_one_le_norm_sub_one₅ μ h1 i)) h1
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    zero_sub, norm_neg, norm_natCast_eq_one_of_not_dvd_prime m hm] at hdiff
  exact lt_irrefl _ hdiff

theorem one_add_pow_eq_one_add_mul_sum_choose {R : Type} [CommRing R] (y : R) (l : ℕ) :
    (1 + y) ^ l = 1 + y * ∑ k ∈ Finset.range l, (l.choose (k + 1) : R) * y ^ k := by
  rw [add_comm, add_pow, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_choose_mul_pow_ne_zero {F : Type} [NormedField F] [IsUltrametricDist F] (l : ℕ) (hp : l.Prime)
    (y : F) (hy1 : ‖y‖ < 1) (hlpos : 0 < ‖(l : F)‖) (h1 : ‖y‖ ^ (l - 1) < ‖(l : F)‖)
    (hnat : ∀ c : ℕ, ‖(c : F)‖ ≤ 1) :
    ∑ k ∈ Finset.range l, (l.choose (k + 1) : F) * y ^ k ≠ 0 := by
  obtain ⟨l1, rfl⟩ : ∃ l1, l = l1 + 1 := ⟨l - 1, by have := hp.two_le; omega⟩
  have hl2 := hp.two_le
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, zero_add, Nat.choose_one_right]
  intro h0
  have hR : ‖∑ k ∈ Finset.range l1, ((l1 + 1).choose (k + 1 + 1) : F) * y ^ (k + 1)‖ <
      ‖((l1 + 1 : ℕ) : F)‖ := by
    have hl1pos : 0 < l1 := by omega
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.mpr hl1pos.ne')
      (fun k => ((l1 + 1).choose (k + 1 + 1) : F) * y ^ (k + 1))
    refine lt_of_le_of_lt hle ?_
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    rcases Nat.lt_or_ge (i + 1 + 1) (l1 + 1) with hlt | hge
    · have hdvd : (l1 + 1) ∣ (l1 + 1).choose (i + 1 + 1) := hp.dvd_choose_self (by omega) (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hcn : ‖((l1 + 1).choose (i + 1 + 1) : F)‖ ≤ ‖((l1 + 1 : ℕ) : F)‖ := by
        rw [hc, Nat.cast_mul, norm_mul]
        calc ‖((l1 + 1 : ℕ) : F)‖ * ‖(c : F)‖ ≤ ‖((l1 + 1 : ℕ) : F)‖ * 1 :=
              mul_le_mul_of_nonneg_left (hnat c) (norm_nonneg _)
          _ = _ := mul_one _
      have hyk : ‖y‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hy1 (by omega)
      calc ‖((l1 + 1).choose (i + 1 + 1) : F)‖ * ‖y‖ ^ (i + 1)
          ≤ ‖((l1 + 1 : ℕ) : F)‖ * ‖y‖ ^ (i + 1) := mul_le_mul_of_nonneg_right hcn (by positivity)
        _ < ‖((l1 + 1 : ℕ) : F)‖ * 1 := mul_lt_mul_of_pos_left hyk hlpos
        _ = _ := mul_one _
    · have hi' : i + 1 = l1 := by omega
      rw [show i + 1 + 1 = l1 + 1 by omega, Nat.choose_self, Nat.cast_one, norm_one, one_mul, hi']
      simpa using h1
  have hsum := congrArg norm h0
  rw [norm_zero] at hsum
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hR.ne
  push_cast at h2 hsum hlpos
  rw [hsum] at h2
  have : ‖((l1 : F) + 1)‖ ≤ 0 := by rw [h2]; exact le_max_right _ _
  linarith

theorem eq_one_of_pow_prime_eq_one_of_norm_lt {l : ℕ} [Fact l.Prime] (ν : EllAdicAlgClosure l) (hν : ν ^ l = 1)
    (h1 : ‖ν - 1‖ ^ (l - 1) < ‖(l : EllAdicAlgClosure l)‖) : ν = 1 := by
  have hp : l.Prime := Fact.out
  have hl2 : 2 ≤ l := hp.two_le
  set y := ν - 1 with hy
  have hlt1 : ‖(l : EllAdicAlgClosure l)‖ < 1 := ellAdicAlgClosure_norm_prime_lt_one l
  have hlpos : 0 < ‖(l : EllAdicAlgClosure l)‖ := ellAdicAlgClosure_norm_prime_pos l
  have hy1 : ‖y‖ < 1 := by
    by_contra hc
    push Not at hc
    have : 1 ≤ ‖y‖ ^ (l - 1) := one_le_pow₀ hc
    linarith
  have hS := sum_choose_mul_pow_ne_zero l hp y hy1 hlpos (by simpa [hy] using h1) (ellAdicAlgClosure_norm_natCast_le_one l)
  have hb := one_add_pow_eq_one_add_mul_sum_choose y l
  rw [hy, add_sub_cancel, hν] at hb
  have h0 : y * ∑ k ∈ Finset.range l, (l.choose (k + 1) : EllAdicAlgClosure l) * y ^ k = 0 := by
    rw [hy]; linear_combination -hb
  have := (mul_eq_zero.mp h0).resolve_right hS
  rw [hy] at this
  exact sub_eq_zero.mp this

end FunctionFieldLFunctionRoots
end G
end PadicSections
