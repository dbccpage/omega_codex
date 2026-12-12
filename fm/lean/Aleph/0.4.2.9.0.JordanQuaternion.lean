/-!
# Integer quaternion model of a plaquette defect

Source: PO-000 Jordan–Lie appendix, the quaternion point. Hamilton multiplication
on `Int^4` contains the units `i`, `j`, `k`. The product `i j` is `k` and
`j i` is `-k`. The commutator loop `i j i⁻¹ j⁻¹` equals `-1`, and its curvature
defect `1 - q0` equals 2.

This is the integer unit model. It is not a classification of formally real
Jordan algebras.

AuthorityEffect: None.

Terms: the four integer components are supplied.
-/

namespace Aleph.JordanQuaternion

structure Quat where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq

def one : Quat := { q0 := 1, q1 := 0, q2 := 0, q3 := 0 }

def neg (a : Quat) : Quat :=
  { q0 := -a.q0, q1 := -a.q1, q2 := -a.q2, q3 := -a.q3 }

def conj (a : Quat) : Quat :=
  { q0 := a.q0, q1 := -a.q1, q2 := -a.q2, q3 := -a.q3 }

def mul (a b : Quat) : Quat where
  q0 := a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3
  q1 := a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2
  q2 := a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1
  q3 := a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0

def curvatureDefect (w : Quat) : Int :=
  1 - w.q0

def qi : Quat := { q0 := 0, q1 := 1, q2 := 0, q3 := 0 }
def qj : Quat := { q0 := 0, q1 := 0, q2 := 1, q3 := 0 }
def qk : Quat := { q0 := 0, q1 := 0, q2 := 0, q3 := 1 }

theorem qi_mul_qj : mul qi qj = qk := by
  decide

theorem qj_mul_qi : mul qj qi = neg qk := by
  decide

theorem non_abelian : mul qi qj ≠ mul qj qi := by
  decide

def commutatorLoop : Quat :=
  mul (mul (mul qi qj) (conj qi)) (conj qj)

theorem commutator_is_neg_one :
    commutatorLoop = { q0 := -1, q1 := 0, q2 := 0, q3 := 0 } := by
  decide

theorem commutator_defect : curvatureDefect commutatorLoop = 2 := by
  decide

theorem flat_identity : curvatureDefect one = 0 := by
  decide

#print axioms non_abelian
#print axioms commutator_defect

end Aleph.JordanQuaternion
