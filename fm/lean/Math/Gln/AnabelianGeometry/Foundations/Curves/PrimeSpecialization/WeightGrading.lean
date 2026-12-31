import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Nets.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {R σ : Type} [CommRing R]

def WeightGradingHom (w : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  MvPolynomial.aeval fun s => Polynomial.C (MvPolynomial.X s) * Polynomial.X ^ (w s)

theorem weightGradingHom_mono1 (w : σ → ℕ) (d : σ →₀ ℕ) :
    WeightGradingHom (R := R) w (MvPolynomial.monomial d 1) =
      Polynomial.C (MvPolynomial.monomial d 1) * Polynomial.X ^ (Finsupp.weight w d) := by
  induction d using Finsupp.induction with
  | zero => simp [WeightGradingHom]
  | single_add i e d _ _ ih =>
    rw [← one_mul (1 : R), ← MvPolynomial.monomial_mul, map_mul, ih, map_add,
      Finsupp.weight_single, smul_eq_mul]
    rw [show (MvPolynomial.monomial (Finsupp.single i e) (1 : R)) = MvPolynomial.X i ^ e from
      (MvPolynomial.X_pow_eq_monomial).symm]
    simp only [map_pow, WeightGradingHom, MvPolynomial.aeval_X, mul_pow, map_mul, pow_add]
    rw [mul_comm e (w i), pow_mul]
    ring

theorem weightGradingHom_mono (w : σ → ℕ) (d : σ →₀ ℕ) (c : R) :
    WeightGradingHom (R := R) w (MvPolynomial.monomial d c) =
      Polynomial.C (MvPolynomial.monomial d c) * Polynomial.X ^ (Finsupp.weight w d) := by
  rw [← mul_one c, ← MvPolynomial.C_mul_monomial, map_mul, weightGradingHom_mono1, map_mul]
  simp [WeightGradingHom, mul_assoc]

theorem coeff_weightGradingHom (w : σ → ℕ) (p : MvPolynomial σ R) (m : ℕ) :
    (WeightGradingHom (R := R) w p).coeff m = MvPolynomial.weightedHomogeneousComponent w m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [weightGradingHom_mono, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, (MvPolynomial.isWeightedHomogeneous_monomial w d c rfl).weightedHomogeneousComponent_same]
    · rw [(MvPolynomial.isWeightedHomogeneous_monomial w d c rfl).weightedHomogeneousComponent_ne m
        h]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

end G
end PadicSections

end
