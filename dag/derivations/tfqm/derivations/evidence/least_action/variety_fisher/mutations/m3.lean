import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Mutant 3: the inverse rho_i dropped (set to 1). Must fail.
theorem m3 {R : Type} [Lean.Grind.CommRing R] (D : Derivation R) (k a ai : R)
    (ha : a * ai = 1) (hk : D k = 0) :
    fisherEL D k (a * a) 1 = -4 * k * D (D a) * ai := by
  have hai := derivation_inv D a ai ha
  have h2 := derivation_two D
  have h1 := derivation_one D
  simp only [fisherEL, Derivation.map_add, Derivation.map_mul, hai, hk, h2, h1]
  grind
