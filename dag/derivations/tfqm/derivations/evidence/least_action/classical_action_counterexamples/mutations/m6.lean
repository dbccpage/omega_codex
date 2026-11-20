import ClassicalActionCounterexamples
open ClassicalActionWave ClassicalActionCounterexamples
-- Mutant 6 (orchestrator): closed form x^2 + 2 sigma^2 instead of x^2 - 2 sigma^2, proof script unchanged. Must fail.
variable {R : Type} [Lean.Grind.CommRing R]
theorem m6 (Dt Dx : Derivation R) (I h mi σ si x G : R)
    (hσ : σ * si = 1) (hsi : Dx si = 0)
    (hx : Dx x = 1) (hGt : Dt G = 0)
    (hG : 2 * Dx G = -(x * si * si) * G) :
    4 * schrodingerResidual Dt Dx I h mi 0 G
      = h * h * mi * si * si * si * si * (x * x + 2 * σ * σ) * G := by
  have hG' : Dx G + Dx G = -(x * si * si) * G := by grind
  have h2 := congrArg Dx hG'
  simp only [Derivation.map_add, Derivation.map_mul] at h2
  have hneg : Dx (-(x * si * si)) = -(si * si) := by
    have := Dx.map_add (-(x * si * si)) (x * si * si)
    have e : -(x * si * si) + x * si * si = 0 := by grind
    rw [e, der_zero] at this
    have h3 := Dx.map_mul (x * si) si
    have h4 := Dx.map_mul x si
    simp only [hx, hsi] at h3 h4
    grind
  have hs : schrodingerResidual Dt Dx I h mi 0 G = h * h * mi * Dx (Dx G) := by
    simp only [schrodingerResidual, hGt]
    grind
  rw [hs]
  have h5 : Dx (Dx G) + Dx (Dx G) = -(si * si) * G - (x * si * si) * Dx G := by
    rw [hneg] at h2
    grind
  grind

