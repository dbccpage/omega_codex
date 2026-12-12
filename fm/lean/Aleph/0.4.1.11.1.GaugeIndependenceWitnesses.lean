import Aleph.«0.4.1.3.0.CoordinateWiseGauge»

/-!
# Independence witnesses for the scalar ℓ¹ endpoint

Source: `atlas/papers/003_projection_obstruction/030_m_compatible_gauge_classification`,
§6 and `gs001_l002_05` (`Enc0523`). The paper's witnesses use real absolute
values on `Fin 2 → ℝ`. This module records the natural-number reading.

Dropping edge-additivity: `max` of the two coordinates is homogeneous and
subadditive, and `max (1, 1) ≠ max (1, 0) + max (0, 1)`.
Dropping faithfulness: the zero diagnostic is additive and still zero on `(1, 0)`.
Dropping unit-direction constancy: `(1, 0)` and `(0, 1)` both have square sum 1,
while `x + 2y` reads 1 and 2.
Dropping a single weight: `x + 2y` is not one scalar times `x + y`. That
negation is `Aleph.CoordinateWiseGauge.ce2_weighted_l1_not_uniform`.

AuthorityEffect: None.

Terms: the two coordinates are natural numbers. Absolute value is not required
on this cone.
-/

namespace Aleph.GaugeIndependenceWitnesses

def leftUnit : Nat × Nat := (1, 0)

def rightUnit : Nat × Nat := (0, 1)

def maxDiagnostic (p : Nat × Nat) : Nat := max p.1 p.2

theorem max_homog (k a b : Nat) : max (k * a) (k * b) = k * max a b := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left k h)]
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
    rw [Nat.max_eq_left hba, Nat.max_eq_left (Nat.mul_le_mul_left k hba)]

theorem max_subadditive (a b c d : Nat) :
    max (a + c) (b + d) ≤ max a b + max c d := by
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · exact Nat.add_le_add (Nat.le_max_left a b) (Nat.le_max_left c d)
  · exact Nat.add_le_add (Nat.le_max_right a b) (Nat.le_max_right c d)

theorem max_not_additive :
    maxDiagnostic (leftUnit.1 + rightUnit.1, leftUnit.2 + rightUnit.2) ≠
      maxDiagnostic leftUnit + maxDiagnostic rightUnit := by
  decide

def zeroDiagnostic (_p : Nat × Nat) : Nat := 0

theorem zero_additive (p q : Nat × Nat) :
    zeroDiagnostic (p.1 + q.1, p.2 + q.2) =
      zeroDiagnostic p + zeroDiagnostic q := by
  rfl

theorem zero_not_faithful :
    ¬ (∀ p : Nat × Nat, zeroDiagnostic p = 0 ↔ p = (0, 0)) := by
  intro h
  have hleft : leftUnit = (0, 0) := (h leftUnit).mp rfl
  cases hleft

def sqSum (p : Nat × Nat) : Nat := p.1 * p.1 + p.2 * p.2

def anisotropic (p : Nat × Nat) : Nat := p.1 + 2 * p.2

theorem anisotropic_faithful (p : Nat × Nat) :
    anisotropic p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    cases p with
    | mk a b =>
      have : a + 2 * b = 0 := h
      have hb : b = 0 := by omega
      have ha : a = 0 := by omega
      simp [ha, hb]
  · intro h
    simp [h, anisotropic]

theorem anisotropic_homog (k : Nat) (p : Nat × Nat) :
    anisotropic (k * p.1, k * p.2) = k * anisotropic p := by
  simp [anisotropic, Nat.mul_add, Nat.mul_left_comm]

theorem anisotropic_subadditive (p q : Nat × Nat) :
    anisotropic (p.1 + q.1, p.2 + q.2) ≤ anisotropic p + anisotropic q := by
  simp [anisotropic]
  omega

theorem left_and_right_are_square_units :
    sqSum leftUnit = 1 ∧ sqSum rightUnit = 1 := by
  decide

theorem anisotropic_not_direction_constant :
    sqSum leftUnit = 1 ∧ sqSum rightUnit = 1 ∧
      anisotropic leftUnit ≠ anisotropic rightUnit := by
  decide

theorem weighted_not_one_scalar :
    ¬ (∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) :=
  Aleph.CoordinateWiseGauge.ce2_weighted_l1_not_uniform

#print axioms max_not_additive
#print axioms zero_not_faithful
#print axioms anisotropic_not_direction_constant
#print axioms weighted_not_one_scalar
#print axioms max_homog
#print axioms anisotropic_faithful

end Aleph.GaugeIndependenceWitnesses
