import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

def CeilDivTwoMul (l j : ℕ) : ℕ := (l + 2 * j - 1) / (2 * j)

theorem ceilDivTwoMul_bounds {l j : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    l ≤ 2 * j * CeilDivTwoMul l j ∧ 2 * j * CeilDivTwoMul l j < l + 2 * j := by
  unfold CeilDivTwoMul
  have h2 : 0 < 2 * j := by omega
  have e1 := Nat.div_add_mod (l + 2 * j - 1) (2 * j)
  have e2 := Nat.mod_lt (l + 2 * j - 1) h2
  constructor
  · by_contra h
    push Not at h
    omega
  · omega

theorem two_le_ceilDivTwoMul {l j : ℕ} (hj : 2 ≤ j) (hjl : 2 * j < l) : 2 ≤ CeilDivTwoMul l j := by
  obtain ⟨h1, h2⟩ := ceilDivTwoMul_bounds (l := l) (j := j) (by omega) (by omega)
  by_contra h
  push Not at h
  interval_cases hc : CeilDivTwoMul l j <;> omega

theorem two_mul_ceilDivTwoMul_lt {l j : ℕ} (hj : 2 ≤ j) (hjl : 2 * j < l) : 2 * CeilDivTwoMul l j < l := by
  obtain ⟨h1, h2⟩ := ceilDivTwoMul_bounds (l := l) (j := j) (by omega) (by omega)
  set c := CeilDivTwoMul l j
  by_contra h
  push Not at h
  have : 2 * j * c ≥ 4 * c := by nlinarith
  omega

theorem Lrh_eq_of_bounds {l : ℕ} (hl : 1 ≤ l) (a q : ℤ) (h1 : q * (2 * l) ≤ 2 * a + l)
    (h2 : 2 * a + l < (q + 1) * (2 * l)) : Lrh l a = q := by
  unfold Lrh
  have hb : (0 : ℤ) < 2 * l := by omega
  have e := Int.emod_add_mul_ediv (2 * a + l) (2 * l)
  have r0 := Int.emod_nonneg (2 * a + l) (ne_of_gt hb)
  have r1 := Int.emod_lt_of_pos (2 * a + l) hb
  set r := (2 * a + l) % (2 * (l : ℤ))
  set d := (2 * a + l) / (2 * (l : ℤ))
  rcases lt_trichotomy d q with h | h | h
  · have : d + 1 ≤ q := by omega
    nlinarith
  · exact h
  · have : q + 1 ≤ d := by omega
    nlinarith

theorem Lrh_mul_ceilDivTwoMul_eq_one {l j : ℕ} (hj : 2 ≤ j) (hjl : 2 * j < l) :
    Lrh l ((j : ℤ) * (CeilDivTwoMul l j : ℤ)) = 1 := by
  obtain ⟨h1, h2⟩ := ceilDivTwoMul_bounds (l := l) (j := j) (by omega) (by omega)
  have a1 : (l : ℤ) ≤ 2 * (j : ℤ) * (CeilDivTwoMul l j : ℤ) := by exact_mod_cast h1
  have a2 : 2 * (j : ℤ) * (CeilDivTwoMul l j : ℤ) < l + 2 * j := by exact_mod_cast h2
  have a3 : (2 * j : ℤ) < l := by exact_mod_cast hjl
  apply Lrh_eq_of_bounds (by omega) <;> nlinarith

theorem Lrh_mul_eq_zero_of_lt {l j c : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) (hc : 2 * j * c < l) :
    Lrh l ((j : ℤ) * (c : ℤ)) = 0 := by
  have a1 : 2 * (j : ℤ) * (c : ℤ) < l := by exact_mod_cast hc
  have a2 : (0 : ℤ) ≤ (j : ℤ) * c := by positivity
  apply Lrh_eq_of_bounds hl <;> nlinarith

theorem rounding_mul_eq_zero_of_lt_ceilDivTwoMul {l j c : ℕ} (hj : 2 ≤ j) (hjl : 2 * j < l) (hc : c < CeilDivTwoMul l j) :
    Lrh l ((j : ℤ) * (c : ℤ)) = 0 := by
  obtain ⟨h1, h2⟩ := ceilDivTwoMul_bounds (l := l) (j := j) (by omega) (by omega)
  apply Lrh_mul_eq_zero_of_lt (by omega) (by omega)
  by_contra h
  push Not at h
  have : 2 * j * (c + 1) ≤ 2 * j * CeilDivTwoMul l j := Nat.mul_le_mul_left _ hc
  have e : 2 * j * (c + 1) = 2 * j * c + 2 * j := by ring
  omega

end G
end PadicSections
