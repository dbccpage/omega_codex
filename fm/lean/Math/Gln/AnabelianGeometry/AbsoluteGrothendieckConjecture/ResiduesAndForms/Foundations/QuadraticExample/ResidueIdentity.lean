import Mathlib.Tactic

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
noncomputable section

section QuarticResidueField
variable {E : Type*} [Field E]

def quarticOneToFour (z : E) : E := (z - 1) * (z - 2) * (z - 3) * (z - 4)

def quadraticDeriv (T1 T2 z : E) : E := T1 + 2 * T2 * z

def multiplierFun (T1 T2 z : E) : E := -6 / (quarticOneToFour z * quadraticDeriv T1 T2 z)

theorem residue_theorem_quadratic_denominator (r s T2 : E) (hT2 : T2 ≠ 0) (hrs : r - s ≠ 0) (hr : quarticOneToFour r ≠ 0)
    (hs : quarticOneToFour s ≠ 0) (m : ℕ) (hm : m ≤ 4) :
    multiplierFun (-(T2 * (r + s))) T2 r * r ^ m + multiplierFun (-(T2 * (r + s))) T2 s * s ^ m =
      (-1) * 1 ^ m / (T2 * (1 - r) * (1 - s)) + 3 * 2 ^ m / (T2 * (2 - r) * (2 - s)) +
      (-3) * 3 ^ m / (T2 * (3 - r) * (3 - s)) + 1 * 4 ^ m / (T2 * (4 - r) * (4 - s)) := by
  have h1r : r - 1 ≠ 0 := fun h => hr (by simp [quarticOneToFour, h])
  have h2r : r - 2 ≠ 0 := fun h => hr (by simp [quarticOneToFour, h])
  have h3r : r - 3 ≠ 0 := fun h => hr (by simp [quarticOneToFour, h])
  have h4r : r - 4 ≠ 0 := fun h => hr (by simp [quarticOneToFour, h])
  have h1s : s - 1 ≠ 0 := fun h => hs (by simp [quarticOneToFour, h])
  have h2s : s - 2 ≠ 0 := fun h => hs (by simp [quarticOneToFour, h])
  have h3s : s - 3 ≠ 0 := fun h => hs (by simp [quarticOneToFour, h])
  have h4s : s - 4 ≠ 0 := fun h => hs (by simp [quarticOneToFour, h])
  have g1 : (1 : E) - r ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h1r
  have g2 : (2 : E) - r ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h2r
  have g3 : (3 : E) - r ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h3r
  have g4 : (4 : E) - r ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h4r
  have k1 : (1 : E) - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h1s
  have k2 : (2 : E) - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h2s
  have k3 : (3 : E) - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h3s
  have k4 : (4 : E) - s ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h4s
  have hsr : s - r ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hrs
  have gr : quadraticDeriv (-(T2 * (r + s))) T2 r = T2 * (r - s) := by unfold quadraticDeriv; ring
  have gs : quadraticDeriv (-(T2 * (r + s))) T2 s = T2 * (s - r) := by unfold quadraticDeriv; ring
  unfold multiplierFun
  rw [gr, gs]
  unfold quarticOneToFour
  interval_cases m <;> (field_simp; ring)

end QuarticResidueField
end
end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
