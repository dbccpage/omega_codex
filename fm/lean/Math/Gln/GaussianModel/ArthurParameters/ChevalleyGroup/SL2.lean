import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

namespace ArthurParameters.SL2
open Matrix
open scoped MatrixGroups
variable {R S : Type} [CommRing R] [CommRing S] (m : SL(2, R)) (c d : R) (z : Rˣ) (f : R →+* S)

def upper : SL(2, R) := ⟨!![1, c; 0, 1], by simp⟩
def lower : SL(2, R) := ⟨!![1, 0; c, 1], by simp⟩
def diag : SL(2, R) := ⟨!![z.1, 0; 0, z⁻¹.1], by simp⟩
def weyl : SL(2, R) := ⟨!![0, 1; -1, 0], by simp⟩

theorem det_eq : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := (det_fin_two _).symm.trans m.2
theorem mul_apply (m' : SL(2, R)) (i j) : (m * m') i j = m i 0 * m' 0 j + m i 1 * m' 1 j := Matrix.mul_apply.trans (Fin.sum_univ_two _)

variable {m} in
theorem ext {m' : SL(2, R)} (a : m 0 0 = m' 0 0) (b : m 0 1 = m' 0 1) (c : m 1 0 = m' 1 0) (d : m 1 1 = m' 1 1) : m = m' :=
  Matrix.SpecialLinearGroup.ext _ _ (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨a, b⟩, Fin.forall_fin_two.2 ⟨c, d⟩⟩)

@[simp] theorem coe_upper : (upper c).1 = !![1, c; 0, 1] := rfl
@[simp] theorem coe_lower : (lower c).1 = !![1, 0; c, 1] := rfl
@[simp] theorem coe_diag : (diag z).1 = !![z.1, 0; 0, z⁻¹.1] := rfl
@[simp] theorem coe_weyl : (weyl : SL(2, R)).1 = !![0, 1; -1, 0] := rfl

set_option backward.isDefEq.respectTransparency false

def twist : SL(2, R) →* SL(2, R) :=
  .mk' (fun m => ⟨!![m 0 0, z * m 0 1; z⁻¹ * m 1 0, m 1 1], by
    rw [det_fin_two_of]; linear_combination det_eq m - m 0 1 * m 1 0 * z.mul_inv⟩) fun m m' => by
    have := z.mul_inv
    apply ext <;> simp only [mul_apply] <;> simp <;> grind

@[simp] theorem coe_twist : (twist z m).1 = !![m 0 0, z * m 0 1; z⁻¹ * m 1 0, m 1 1] := rfl
@[simp] theorem twist_one : twist 1 m = m := by apply ext <;> simp
@[simp] theorem twist_upper : twist z (upper c) = upper (z * c) := by apply ext <;> simp
@[simp] theorem twist_lower : twist z (lower c) = lower (z⁻¹ * c) := by apply ext <;> simp
@[simp] theorem twist_diag (u) : twist z (diag u) = diag u := by apply ext <;> simp
theorem twist_twist (u) : twist z (twist u m) = twist (z * u) m := by apply ext <;> simp <;> ring
@[simp] theorem map_upper : (upper c).map f = upper (f c) := by apply ext <;> simp
@[simp] theorem map_lower : (lower c).map f = lower (f c) := by apply ext <;> simp
@[simp] theorem map_diag : (diag z).map f = diag (Units.map f z) := by apply ext <;> simp
@[simp] theorem map_weyl : weyl.map f = weyl := by apply ext <;> simp
theorem map_twist : (twist z m).map f = twist (Units.map f z) (m.map f) := by apply ext <;> simp
@[simp] theorem upper_zero : upper (0 : R) = 1 := by apply ext <;> simp
@[simp] theorem lower_zero : lower (0 : R) = 1 := by apply ext <;> simp
theorem upper_add : upper (c + d) = upper c * upper d := by apply ext <;> simp [add_comm]
theorem lower_add : lower (c + d) = lower c * lower d := by apply ext <;> simp
theorem weyl_eq : (weyl : SL(2, R)) = upper 1 * lower (-1) * upper 1 := by apply ext <;> simp
theorem weyl_mul_weyl : (weyl : SL(2, R)) * weyl = diag (-1) := by apply ext <;> simp
theorem diag_mul_weyl : diag z * weyl = upper z.1 * lower (-z⁻¹.1) * upper z.1 := by apply ext <;> simp

variable {m}
theorem eq_of_unit (e : m 1 0 = z) : m = upper ((m 0 0 - 1) * z⁻¹) * lower z.1 * upper ((m 1 1 - 1) * z⁻¹) := by
  have := z.mul_inv
  have := det_eq m
  apply ext <;> simp <;> grind

theorem gauss (e : m 0 0 = z) : m = lower (m 1 0 * z⁻¹) * diag z * upper (m 0 1 * z⁻¹) := by
  have := z.mul_inv
  have := det_eq m
  apply ext <;> simp <;> grind

variable (m) in
theorem exists_word [IsLocalRing R] : ∃ a b c d, m = lower a * (upper b * lower c * upper d) := by
  obtain ⟨a, z, e⟩ : ∃ a : R, IsUnit ((lower (-a) * m) 1 0) := by
    have : IsUnit (m 1 0 * -(m 0 1 + m 1 1) + (m 0 0 + m 1 0) * m 1 1) := by
      convert isUnit_one (M := R); linear_combination det_eq m
    obtain h | h := IsLocalRing.isUnit_or_isUnit_of_isUnit_add this
    · exact ⟨0, by rw [mul_apply]; simpa using isUnit_of_mul_isUnit_left h⟩
    · exact ⟨-1, by rw [mul_apply]; simpa using isUnit_of_mul_isUnit_left h⟩
  exact ⟨a, _, _, _, .trans (by rw [← mul_assoc, ← lower_add]; simp) congr(lower a * $(eq_of_unit z e.symm))⟩

end ArthurParameters.SL2
