import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.IteratedLeibniz
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.Coefficient

namespace PadicSections
namespace G

open Polynomial Finset

variable {A : Type} [CommRing A]

theorem isUnit_factorial_cast_of_lt_char (p : ℕ) [Fact p.Prime] [CharP A p] {i : ℕ} (hi : i < p) :
    IsUnit ((i.factorial : ℕ) : A) :=
  isUnit_natCast_of_not_dvd_char p _ (fun h => by
    have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h; omega)

noncomputable def invFactorial (A : Type) [CommRing A] (i : ℕ) : A :=
  Ring.inverse ((i.factorial : ℕ) : A)

theorem invFactorial_mul_invFactorial (p : ℕ) [Fact p.Prime] [CharP A p] {i j : ℕ} (h : i + j < p) :
    invFactorial A i * invFactorial A j = ((i + j).choose i : A) * invFactorial A (i + j) := by
  have ui := isUnit_factorial_cast_of_lt_char (A := A) p (show i < p by omega)
  have uj := isUnit_factorial_cast_of_lt_char (A := A) p (show j < p by omega)
  have un := isUnit_factorial_cast_of_lt_char (A := A) p h
  have key : (((i + j).factorial : ℕ) : A) =
      ((i + j).choose i : A) * (i.factorial : A) * (j.factorial : A) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]; push_cast; ring
  refine (ui.mul uj).mul_right_cancel ?_
  unfold invFactorial
  calc Ring.inverse ((i.factorial : ℕ) : A) * Ring.inverse ((j.factorial : ℕ) : A) *
        (((i.factorial : ℕ) : A) * ((j.factorial : ℕ) : A))
      = (Ring.inverse ((i.factorial : ℕ) : A) * ((i.factorial : ℕ) : A)) *
        (Ring.inverse ((j.factorial : ℕ) : A) * ((j.factorial : ℕ) : A)) := by ring
    _ = 1 := by rw [Ring.inverse_mul_cancel _ ui, Ring.inverse_mul_cancel _ uj, one_mul]
    _ = Ring.inverse (((i + j).factorial : ℕ) : A) * (((i + j).factorial : ℕ) : A) :=
        (Ring.inverse_mul_cancel _ un).symm
    _ = _ := by rw [key]; ring

theorem invFactorial_zero : invFactorial A 0 = 1 := by
  simp [invFactorial, Ring.inverse_one]

theorem invFactorial_one : invFactorial A 1 = 1 := by
  simp [invFactorial, Ring.inverse_one]

theorem invFactorial_eq_succ_mul (p : ℕ) [Fact p.Prime] [CharP A p] {d : ℕ} (h : d + 1 < p) :
    invFactorial A d = invFactorial A (d + 1) * ((d : A) + 1) := by
  have := invFactorial_mul_invFactorial (A := A) p h
  rw [invFactorial_one, mul_one, Nat.choose_succ_self_right] at this
  rw [this]; push_cast; ring

theorem invFactorial_char_sub_one (p : ℕ) [Fact p.Prime] [CharP A p] : invFactorial A (p - 1) = -1 := by
  have hp : p.Prime := Fact.out
  have u := isUnit_factorial_cast_of_lt_char (A := A) p (show p - 1 < p by have := hp.one_lt; omega)
  have hw : (((p - 1).factorial : ℕ) : A) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) A) (ZMod.wilsons_lemma (p := p))
    rw [map_natCast, map_neg, map_one] at this
    exact this
  have := Ring.inverse_mul_cancel _ u
  rw [hw] at this
  unfold invFactorial
  rw [hw]
  linear_combination -this

end G
end PadicSections
