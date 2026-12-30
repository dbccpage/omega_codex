import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.TotalDegreeAbsoluteValue

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.MinpolyDegreeBoundStatements Polynomial

def absDeg (p d : ℕ) [Fact p.Prime] : AbsoluteValue (Ap p d) ℝ where
  toFun a := if a = 0 then 0 else 2 ^ a.totalDegree
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, mul_ne_zero ha hb, if_false,
      MvPolynomial.totalDegree_mul_of_isDomain ha hb, pow_add]
  nonneg' a := by split_ifs <;> positivity
  eq_zero' a := by
    constructor
    · intro h; by_contra ha; simp only [ha, if_false] at h
      exact pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0) h
    · intro h; simp [h]
  add_le' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases hab : a + b = 0
    · simp only [hab, if_true, ha, hb, if_false]; positivity
    simp only [ha, hb, hab, if_false]
    have h1 := MvPolynomial.totalDegree_add a b
    rcases le_total a.totalDegree b.totalDegree with h | h
    · have : (2 : ℝ) ^ (a + b).totalDegree ≤ 2 ^ b.totalDegree :=
        pow_le_pow_right₀ (by norm_num) (h1.trans (max_le h le_rfl))
      linarith [pow_pos (two_pos : (0 : ℝ) < 2) a.totalDegree]
    · have : (2 : ℝ) ^ (a + b).totalDegree ≤ 2 ^ a.totalDegree :=
        pow_le_pow_right₀ (by norm_num) (h1.trans (max_le le_rfl h))
      linarith [pow_pos (two_pos : (0 : ℝ) < 2) b.totalDegree]

theorem absDeg_eq_two_pow_totalDegree (p d : ℕ) [Fact p.Prime] (a : Ap p d) (ha : a ≠ 0) :
    absDeg p d a = 2 ^ a.totalDegree := by
  simp [absDeg, ha]

theorem isNonarchimedean_absDeg (p d : ℕ) [Fact p.Prime] : IsNonarchimedean (absDeg p d) := by
  intro a b
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hab : a + b = 0
  · rw [hab, map_zero]; exact le_max_of_le_left (by positivity)
  rw [absDeg_eq_two_pow_totalDegree p d _ ha, absDeg_eq_two_pow_totalDegree p d _ hb, absDeg_eq_two_pow_totalDegree p d _ hab]
  have h1 := MvPolynomial.totalDegree_add a b
  rcases le_total a.totalDegree b.totalDegree with h | h
  · exact le_max_of_le_right (pow_le_pow_right₀ (by norm_num) (h1.trans (max_le h le_rfl)))
  · exact le_max_of_le_left (pow_le_pow_right₀ (by norm_num) (h1.trans (max_le le_rfl h)))

end PadicSections.G.TotalDegreeAbsoluteValue
