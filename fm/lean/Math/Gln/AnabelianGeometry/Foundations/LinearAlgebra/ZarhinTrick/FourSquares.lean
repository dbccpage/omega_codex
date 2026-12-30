import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.HenselSquareRoot

namespace PadicSections.G

theorem exists_padic_sum_four_squares_eq_neg_one (p : ℕ) [hp : Fact p.Prime] :
    ∃ a b c d : ℚ_[p], a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := by
  by_cases h2 : p = 2
  · subst h2
    have e1 : ((1 ^ 2 + 7 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
    have e2 : ((2 * 1 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
    obtain ⟨z, hz⟩ := exists_padicInt_sq_add_eq_zero_of_hensel 2 1 7 (by
      rw [e1, e2, PadicInt.norm_p_pow, PadicInt.norm_p]; norm_num)
    have hq : ((z : ℚ_[2])) ^ 2 + 7 = 0 := by
      have := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hz
      push_cast at this
      exact this
    exact ⟨z, 2, 1, 1, by linear_combination hq⟩
  · obtain ⟨x, y, hxy, hx⟩ : ∃ x y : ZMod p, x ^ 2 + y ^ 2 = -1 ∧ x ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p (-1)
      by_cases hx : x = 0
      · refine ⟨y, x, by linear_combination hxy, ?_⟩
        rintro rfl
        subst hx
        have : (0 : ZMod p) = -1 := by simpa using hxy
        have h1 : (1 : ZMod p) = 0 := by linear_combination this
        exact one_ne_zero h1
      · exact ⟨x, y, hxy, hx⟩
    set a : ℤ := (x.val : ℤ)
    set b : ℤ := (y.val : ℤ)
    have hxa : ((a : ℤ) : ZMod p) = x := by simp [a]
    have hyb : ((b : ℤ) : ZMod p) = y := by simp [b]
    have hd : (p : ℤ) ∣ a ^ 2 + (b ^ 2 + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hxa, hyb]
      linear_combination hxy
    have hnd : ¬ (p : ℤ) ∣ 2 * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hxa]
      intro h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
        rw [ZMod.natCast_eq_zero_iff] at this
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
      · exact hx h0
    have hn1 : ‖((2 * a : ℤ) : ℤ_[p])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hnd))
    obtain ⟨z, hz⟩ := exists_padicInt_sq_add_eq_zero_of_hensel p a (b ^ 2 + 1) (by
      rw [hn1, one_pow]; exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hd)
    have hq : ((z : ℚ_[p])) ^ 2 + ((b : ℚ_[p]) ^ 2 + 1) = 0 := by
      have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
      push_cast at this
      exact this
    exact ⟨z, b, 0, 0, by linear_combination hq⟩

end PadicSections.G
