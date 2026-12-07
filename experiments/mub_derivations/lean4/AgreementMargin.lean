import Std

/-!
The exact arithmetic used by the agreement-margin checker. The collision
lower bound is an input. Each list entry is an upper/lower comparison on
the magnitude of an outcome-probability deviation from 1/6.
-/
namespace MUB.AgreementMargin

def squareSum (xs : List Rat) : Rat :=
  (xs.map (fun x => x * x)).sum

theorem squareSum_le (xs : List Rat) (cap : Rat)
    (bounded : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ cap) :
    squareSum xs ≤ (xs.length : Rat) * (cap * cap) := by
  induction xs with
  | nil => simp [squareSum]
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have tail := ih (fun y hy => bounded y (by simp [hy]))
    have hprod := Rat.mul_nonneg (a := cap - x) (b := cap + x) (by grind) (by grind)
    simp [squareSum, List.map_cons, List.sum_cons] at *
    grind

/-- The 18 true deviations are within the reported tolerance plus calibration.
Any supplied floor above the resulting ceiling contradicts those bounds. -/
theorem excludes_flat_readings (xs : List Rat) (floor radius calibration : Rat)
    (size : xs.length = 18)
    (floor_le : floor ≤ 1 / 6 + squareSum xs / 3)
    (gap : 1 / 6 + 6 * ((radius + calibration) * (radius + calibration)) < floor) :
    ¬ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ radius + calibration) := by
  intro bounded
  have h := squareSum_le xs (radius + calibration) bounded
  rw [size] at h
  grind

theorem weakest_floor_margin :
    (1/6 : Rat) + 6 * ((1/40 + 1/1000) * (1/40 + 1/1000)) <
      6671528671451/39062500000000 := by grind

end MUB.AgreementMargin
