import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.RamificationBound
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DescentStatements
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceCount

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace IntegerPowerDivisibility

theorem int_div (l : ℕ) (hl : l.Prime) (b s : ℕ) (hbs : b ≤ s) (e : ℕ) (he0 : 0 < e) (hel : ¬ l ^ (b + 1) ∣ e)
    (x y : ℤ) (h : (e : ℤ) * x = (l : ℤ) ^ s * y) : (l : ℤ) ^ (s - b) ∣ x := by
  obtain ⟨c, e', he', hce⟩ := Nat.exists_eq_pow_mul_and_not_dvd he0.ne' l hl.one_lt.ne'
  have hcb : c ≤ b := by
    by_contra hcb
    apply hel
    rw [hce]
    exact Dvd.dvd.mul_right (pow_dvd_pow l (by omega)) _
  have h1 : (l : ℤ) ^ c * ((l : ℤ) ^ (s - c) * y) = (l : ℤ) ^ c * ((e' : ℤ) * x) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ← h, hce]
    push_cast; ring
  have h2 := mul_left_cancel₀ (pow_ne_zero c (by exact_mod_cast hl.ne_zero)) h1
  have h3 : (l : ℤ) ^ (s - b) ∣ (e' : ℤ) * x := by
    rw [← h2]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  have hcop : IsCoprime ((l : ℤ) ^ (s - b)) (e' : ℤ) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime l e' := (Nat.Prime.coprime_iff_not_dvd hl).2 he'
    exact_mod_cast this
  exact hcop.dvd_of_dvd_mul_left h3

end IntegerPowerDivisibility

end PadicSections.G.Mv
