import Gln.GaussianModel.Cohomology.Motive.FieldExtension
import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProjectiveBundle
import Gln.GaussianModel.Cohomology.State.Main
namespace GaussianCohomology.Motive
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace Finset

theorem singlet {A : Type*} [CommRing A] {a b x : A} {n : ℕ} (ha : a ^ (n + 1) * x = 0) (hb : b ^ (n + 1) = 0) :
    ∃ y, (a + b) * y = 0 ∧ y * y = ((-1) ^ n * (n + 1) : ℤ) • (x * (a ^ n * x) * b ^ n) := by
  refine ⟨∑ i ∈ range (n + 1), (-a) ^ i * b ^ (n - i) * x, ?_, ?_⟩
  · have := geom_sum₂_mul (-a) b (n + 1)
    rw [Nat.add_sub_cancel, neg_pow a (n + 1)] at this
    rw [← sum_mul]; linear_combination -x * this - (-1) ^ (n + 1) * ha + x * hb
  rw [sum_mul_sum, sum_eq_card_nsmul (b := (-a) ^ n * x * x * b ^ n), neg_pow]
  · simp; ring
  intro i hi
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [sum_eq_single_of_mem l (by simp)]
  · simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_add]; ring
  intro j hj ne
  rcases ne.lt_or_gt with h | h
  · have := pow_eq_zero_of_le (show i + l + 1 ≤ i + l - i + (i + l - j) by omega) hb
    linear_combination (-a) ^ i * (-a) ^ j * x * x * this
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    linear_combination (-1) ^ (i + l + 1) * (-a) ^ c * x * b ^ (i + l - i) * b ^ (i + l - (l + c + 1)) * ha

variable (k R : Type) [Field k] [OpField R] [Algebra k R] (n : ℕ)

theorem space_pow : (logLine (1 : ℤ) : ClassSpace (space k (Fin (n + 1))) R) ^ (n + 1) = 0 := by
  simpa only [chern_pow_eq_mul, mul_one, zero_apply] using congr($(chern_space_pow (k := k) (R := R) (Nat.card_fin (n + 1))) 1)

theorem space_chi : chi ((logLine (1 : ℤ) : ClassSpace (space k (Fin (n + 1))) R) ^ n) = 1 := by
  simpa only [chern_pow_eq_mul, mul_one] using chi_chern_space_pow (k := k) (R := R) (Nat.card_fin (n + 1))

variable {k R} in
theorem eq_zero_of_dot [Infinite k] [IsHard (lin R)] {X : Variety k} [X.Projective] [X.IsSmooth] (x : ClassSpace X R) (h : ∀ y, x ⬝ y = 0) : x = 0 :=
  eq_zero_of_chi (by simpa only [dot_def] using h)

end GaussianCohomology.Motive
