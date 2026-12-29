import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeChargePhaseDescent

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 0fcb36af3034287075ea953adc19ced5b2d67b1b10eff5e941f770185492033b
-/

/-!
Exact obstruction to Definition 2 on PDF page 22 of Nielsen's supplied paper.
The same circle element has representatives 0 and 2*pi. Multiplication of
representatives by charge 1/2 does not descend to a function on the circle.
This proves a defect in that definition, not a theorem about physical charges,
connections, bundle topology, or the rest of the proposed theory.
-/
namespace GaugeChargePhaseDescent

theorem same_circle_phase : Circle.exp (0 : ℝ) = Circle.exp (2 * Real.pi) := by
  simp

theorem half_charge_changes_identity_test :
    Circle.exp ((1 / 2 : ℝ) * 0) = 1 ∧
    Circle.exp ((1 / 2 : ℝ) * (2 * Real.pi)) ≠ 1 := by
  constructor
  · simp
  · rw [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring]
    exact Circle.exp_pi_ne_one

theorem no_half_charge_descent :
    ¬ ∃ f : Circle → Circle, ∀ θ : ℝ,
      f (Circle.exp θ) = Circle.exp ((1 / 2 : ℝ) * θ) := by
  rintro ⟨f, hf⟩
  have h := congrArg f same_circle_phase
  rw [hf 0, hf (2 * Real.pi)] at h
  exact half_charge_changes_identity_test.2
    (h.symm.trans half_charge_changes_identity_test.1)

/-- The exact repair of the phase-descent condition: restrict charges to integers.
No bundle topology or physical quantization claim is part of this equivalence. -/
theorem charge_descends_iff_integer (q : ℝ) :
    (∃ f : Circle → Circle, ∀ θ : ℝ,
      f (Circle.exp θ) = Circle.exp (q * θ)) ↔ ∃ n : ℤ, q = n := by
  constructor
  · rintro ⟨f, hf⟩
    have h := congrArg f same_circle_phase
    rw [hf 0, hf (2 * Real.pi)] at h
    have hphase : Circle.exp (q * (2 * Real.pi)) = 1 := by
      simpa using h.symm
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hphase
    exact ⟨n, mul_right_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨fun z => z ^ n, fun θ => (Circle.exp_intCast_mul θ n).symm⟩

end GaugeChargePhaseDescent

#print axioms GaugeChargePhaseDescent.same_circle_phase
#print axioms GaugeChargePhaseDescent.half_charge_changes_identity_test
#print axioms GaugeChargePhaseDescent.no_half_charge_descent
#print axioms GaugeChargePhaseDescent.charge_descends_iff_integer
