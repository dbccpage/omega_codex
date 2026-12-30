import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.CommutatorStatements

noncomputable section

namespace PadicSections
namespace G

theorem liftingTheExponentStep_holds : LiftingTheExponentStep := by
  intro l x hl hx hdvd
  have : Fact l.Prime := ⟨hl⟩
  by_cases hl2 : l = 2
  · subst hl2
    simp only [if_true] at hdvd
    obtain ⟨j, hj⟩ := hdvd
    have hx1 : x + 1 = 2 * (2 * j + 1) := by omega
    have h := padicValNat.pow_two_sub_pow (x := x) (y := 1) (by omega) (by omega) (by omega)
      (n := 2) (by norm_num) (by norm_num)
    have hv2 : padicValNat 2 (x + 1) = 1 := by
      rw [hx1, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by omega)]
    rw [one_pow, hv2, padicValNat.self (by norm_num)] at h
    omega
  · simp only [hl2, if_false] at hdvd
    have hodd : Odd l := hl.odd_of_ne_two hl2
    have hnd : ¬ l ∣ x := by
      intro h
      have h1 := Nat.dvd_sub h hdvd
      rw [Nat.sub_sub_self (by omega)] at h1
      exact hl.one_lt.ne' (Nat.dvd_one.1 h1)
    have h := padicValNat.pow_sub_pow (p := l) hodd (x := x) (y := 1) (by omega) hdvd hnd
      (n := l) hl.ne_zero
    rw [one_pow, padicValNat.self hl.one_lt] at h
    exact h

end G
end PadicSections
