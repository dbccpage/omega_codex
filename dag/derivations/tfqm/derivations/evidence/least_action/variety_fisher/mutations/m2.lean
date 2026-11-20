import VarietyFisher
open ClassicalActionWave VarietyFisher

-- Mutant 2: sign of Q flipped in the Hamilton-Jacobi hypothesis. Must fail.
theorem m2 {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R) (I h hi mi k V a ai φ E : R)
    (hI : I * I = -1) (hh : h * hi = 1) (hIx : Dx I = 0) (hhix : Dx hi = 0)
    (hEt : Dt E = I * hi * Dt φ * E) (hEx : Dx E = I * hi * Dx φ * E)
    (ha : a * ai = 1) (hk : Dx k = 0) (hk8 : 8 * k = h * h * mi)
    (hHJ : hamiltonJacobiResidual Dt Dx mi V φ - 2 * fisherEL Dx k (a * a) (ai * ai) = 0)
    (hC : continuityResidual Dt Dx mi a φ = 0) :
    schrodingerResidual Dt Dx I h mi V (a * E) = 0 := by
  have key := residual_identity Dt Dx I h hi mi V a φ E hI hh hIx hhix hEt hEx
  rw [fisher_el_eq_q Dx k a ai ha hk] at hHJ
  have hH : hamiltonJacobiResidual Dt Dx mi V φ = -8 * k * Dx (Dx a) * ai := by grind
  rw [hH, hC] at key
  have h0 : a * schrodingerResidual Dt Dx I h mi V (a * E) = 0 := by
    rw [key, ← hk8]; grind
  have h2 : schrodingerResidual Dt Dx I h mi V (a * E)
      = ai * (a * schrodingerResidual Dt Dx I h mi V (a * E)) := by grind
  rw [h2, h0]; grind
