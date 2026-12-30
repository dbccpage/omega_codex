import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type} [Field F] (v : Valuation F NNReal)

theorem nnreal_valuation_natCast_le_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (v.map_add _ _).trans (max_le ih (by simp))

theorem nnreal_valuation_intCast_le_one (n : ℤ) : v (n : F) ≤ 1 := by
  cases n with
  | ofNat n => simpa using nnreal_valuation_natCast_le_one v n
  | negSucc n =>
    rw [Int.cast_negSucc, Valuation.map_neg]
    exact_mod_cast nnreal_valuation_natCast_le_one v (n + 1)

theorem valuation_primeRootOfUnity_sub_one_lt_one {p : ℕ} (hp : p.Prime) (hv : v (p : F) < 1) {z : F} (hz : z ^ p = 1) :
    v (z - 1) < 1 := by
  have hz1 : v z = 1 := by
    have h : v z ^ p = 1 := by rw [← map_pow, hz, map_one]
    exact (pow_eq_one_iff_of_nonneg (by positivity) hp.ne_zero).1 h
  have hzO : z ∈ v.integer := by show v z ≤ 1; rw [hz1]
  have hmO : (-1 : F) ∈ v.integer := by show v (-1) ≤ 1; simp
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨z, hzO⟩ : v.integer) ⟨-1, hmO⟩
  have hr' := congrArg Subtype.val hr
  simp only [Subring.coe_add, Subring.coe_pow, Subring.coe_mul, Subring.coe_natCast] at hr'
  have hrv : v (r : F) ≤ 1 := r.2
  have h1 : v (1 + (-1 : F) ^ p) ≤ v (p : F) := by
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2; norm_num
    · simp [hodd.neg_one_pow]
  have h2 : v ((p : F) * z * (-1) * r) ≤ v (p : F) := by
    simp only [map_mul, Valuation.map_neg, map_one, hz1, mul_one]
    exact mul_le_of_le_one_right' hrv
  have h3 : v ((z - 1) ^ p) < 1 := by
    have e : (z - 1) ^ p = (1 + (-1 : F) ^ p) + (p : F) * z * (-1) * r := by
      rw [sub_eq_add_neg, hr', hz]
    rw [e]
    exact lt_of_le_of_lt ((v.map_add _ _).trans (max_le h1 h2)) hv
  by_contra hc
  push Not at hc
  rw [map_pow] at h3
  exact absurd (one_le_pow₀ hc : (1 : NNReal) ≤ _) (not_le.2 h3)

theorem valuation_addChar_eq_one_and_sub_one_le {ka : Type} [Field ka] [Finite ka] {p : ℕ} [CharP ka p] (hp : p.Prime)
    (hv : v (p : F) < 1) (ψ : AddChar ka F) :
    (∀ a, v (ψ a) = 1) ∧ ∃ c : NNReal, c < 1 ∧ ∀ a, v (ψ a - 1) ≤ c := by
  have hpow : ∀ a, ψ a ^ p = 1 := by
    intro a
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  refine ⟨fun a => ?_, ?_⟩
  · have h : v (ψ a) ^ p = 1 := by rw [← map_pow, hpow, map_one]
    exact (pow_eq_one_iff_of_nonneg (by positivity) hp.ne_zero).1 h
  · have := Fintype.ofFinite ka
    refine ⟨Finset.univ.sup (fun a => v (ψ a - 1)), ?_, fun a => Finset.le_sup (f := fun a => v (ψ a - 1)) (Finset.mem_univ a)⟩
    rw [Finset.sup_lt_iff (by simp)]
    intro a _
    exact valuation_primeRootOfUnity_sub_one_lt_one v hp hv (hpow a)

end FunctionFieldLFunctionRoots
end G
end PadicSections
