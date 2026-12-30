import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PsiContract

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial PadicSections.G.StableImageTrace PadicSections.G.PsiSemilinearData

variable {R : Type} [CommRing R] {Y : Finset R}

theorem si_wA_pow_eq_wA_pow_mul (p f κ : ℕ) (hp : p.Prime) (hκ : (p : R) ^ κ = 0)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) [NeZero (p ^ f)] (D : Dat (A0 R Y) (p ^ f))
    (hsy : D.si (yA R Y) = yA R Y ^ (p ^ f))
    (hsc : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (t : ℕ) : D.si (wA Y ^ (p ^ κ * t)) = wA Y ^ (p ^ f * (p ^ κ * t)) := by
  set ι := algebraMap R[X] (A0 R Y)
  have hw : wA Y * ι (VanishingPolyWithZero Y) = 1 := by rw [mul_comm]; exact e_mul_w Y
  have h1 : D.si (wA Y) * ι (expand R (p ^ f) (VanishingPolyWithZero Y)) = 1 := by
    rw [← sigma_algebraMap_eq_algebraMap_expand D hsy hsc, ← map_mul, hw, map_one]
  have h4 : ι (VanishingPolyWithZero Y) ^ (p ^ f * (p ^ κ * t)) = ι (expand R (p ^ f) (VanishingPolyWithZero Y)) ^ (p ^ κ * t) := by
    rw [← mul_assoc, pow_mul, ← map_pow, ← vanishingPolyWithZero_key p f κ hp hκ Y hY, map_pow, ← pow_mul]
  have h2 : D.si (wA Y ^ (p ^ κ * t)) * ι (VanishingPolyWithZero Y) ^ (p ^ f * (p ^ κ * t)) = 1 := by
    rw [h4, map_pow, ← mul_pow, h1, one_pow]
  have h3 : wA Y ^ (p ^ f * (p ^ κ * t)) * ι (VanishingPolyWithZero Y) ^ (p ^ f * (p ^ κ * t)) = 1 := by
    rw [← mul_pow, hw, one_pow]
  calc D.si (wA Y ^ (p ^ κ * t))
      = D.si (wA Y ^ (p ^ κ * t)) * (ι (VanishingPolyWithZero Y) ^ (p ^ f * (p ^ κ * t)) *
          wA Y ^ (p ^ f * (p ^ κ * t))) := by rw [mul_comm (ι (VanishingPolyWithZero Y) ^ _), h3, mul_one]
    _ = wA Y ^ (p ^ f * (p ^ κ * t)) := by rw [← mul_assoc, h2, one_mul]

theorem kc (p f κ : ℕ) (hp : p.Prime) (hκ : (p : R) ^ κ = 0)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) [NeZero (p ^ f)] (D : Dat (A0 R Y) (p ^ f))
    (hsy : D.si (yA R Y) = yA R Y ^ (p ^ f))
    (hsc : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (hy : D.y = yA R Y) (t M K : ℕ) (hK : (p ^ f - 1) * (p ^ κ * t) = M + K)
    (b : A0 R Y) (c : R[X]) (hb : b * algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y) ^ M = algebraMap R[X] (A0 R Y) c)
    (g : R[X]) :
    psi D (b * Phi Y (p ^ κ * t) g) = Phi Y (p ^ κ * t) (contract (p ^ f) (c * VanishingPolyWithZero Y ^ K * g)) := by
  set ι := algebraMap R[X] (A0 R Y)
  set n := p ^ κ * t
  have hQ : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
  have hn : p ^ f * n = M + K + n := by
    rw [← hK]
    conv_lhs => rw [show p ^ f = (p ^ f - 1) + 1 by omega]
    ring
  have hw : wA Y * ι (VanishingPolyWithZero Y) = 1 := by rw [mul_comm]; exact e_mul_w Y
  have hbw : b = ι c * wA Y ^ M := by
    rw [← hb, mul_assoc, ← mul_pow, mul_comm (ι (VanishingPolyWithZero Y)), hw, one_pow, mul_one]
  have key : b * Phi Y n g = D.si (wA Y ^ n) * ι (c * VanishingPolyWithZero Y ^ K * g) := by
    rw [si_wA_pow_eq_wA_pow_mul p f κ hp hκ hY D hsy hsc t, hn, phi_apply, hbw, map_mul, map_mul, map_pow,
      pow_add, pow_add]
    have : wA Y ^ K * ι (VanishingPolyWithZero Y) ^ K = 1 := by rw [← mul_pow, hw, one_pow]
    linear_combination (-(ι c * wA Y ^ M * ι g * wA Y ^ n)) * this
  rw [key, psi_sigma_mul_eq_mul_psi, psi_poly D hsy hsc hy, phi_apply, mul_comm]

end PsiOnFractions
end G
end PadicSections
