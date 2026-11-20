import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Mutant 1: coefficient -4k replaced by -2k (i.e. 8 -> 4 in k = h^2/8m). Must fail.
theorem m1 {R : Type} [Lean.Grind.CommRing R] (D : Derivation R) (k a ai : R)
    (ha : a * ai = 1) (hk : D k = 0) :
    fisherEL D k (a * a) (ai * ai) = -2 * k * D (D a) * ai := by
  have hai := derivation_inv D a ai ha
  have h2 := derivation_two D
  simp only [fisherEL, Derivation.map_add, Derivation.map_mul, hai, hk, h2]
  grind
