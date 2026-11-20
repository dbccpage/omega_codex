import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Mutant 4: D (D a) replaced by D a * D a. Must fail.
theorem m4 {R : Type} [Lean.Grind.CommRing R] (D : Derivation R) (k a ai : R)
    (ha : a * ai = 1) (hk : D k = 0) :
    fisherEL D k (a * a) (ai * ai) = -4 * k * (D a * D a) * ai := by
  have hai := derivation_inv D a ai ha
  have h2 := derivation_two D
  simp only [fisherEL, Derivation.map_add, Derivation.map_mul, hai, hk, h2]
  grind
