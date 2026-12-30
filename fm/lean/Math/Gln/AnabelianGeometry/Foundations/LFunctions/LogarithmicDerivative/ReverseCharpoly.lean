import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LogarithmicDerivative.GeometricSeries

namespace PadicSections
namespace G
namespace CharpolyRevLogDerivative

open PowerSeries

theorem coe_charpolyRev {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    ((M.charpolyRev : Polynomial R) : PowerSeries R) = (1 - (PowerSeries.X : PowerSeries R) • M.map PowerSeries.C).det := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, Matrix.charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j n
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub,
    map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
  split_ifs <;> simp

theorem deriv_charpolyRev {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    PowerSeries.derivative (R := R) ((M.charpolyRev : Polynomial R) : PowerSeries R) =
      ((M.charpolyRev : Polynomial R) : PowerSeries R) * -(geo M * M.map PowerSeries.C).trace := by
  set A := 1 - (PowerSeries.X : PowerSeries R) • M.map PowerSeries.C with hA
  have hB : A.map Polynomial.C * (geo M).map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hA, geo_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  let φ : Polynomial R →+* Polynomial (PowerSeries R) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp PowerSeries.C) (Polynomial.X + Polynomial.C PowerSeries.X)
  have ht : (Polynomial.taylor (PowerSeries.X : PowerSeries R) (M.charpolyRev.map PowerSeries.C)).coeff 1 =
      (Polynomial.derivative M.charpolyRev).eval₂ PowerSeries.C PowerSeries.X := by
    rw [Polynomial.taylor_coeff_one, Polynomial.derivative_map, Polynomial.eval_map]
  have hφ : Polynomial.taylor (PowerSeries.X : PowerSeries R) (M.charpolyRev.map PowerSeries.C) = φ M.charpolyRev := by
    rw [Polynomial.taylor_apply, Polynomial.comp, Polynomial.eval₂_map]; rfl
  have hent : (1 - (Polynomial.X : Polynomial R) • M.map Polynomial.C).map φ =
      A.map Polynomial.C - (Polynomial.X : Polynomial (PowerSeries R)) • (M.map PowerSeries.C).map Polynomial.C := by
    ext i j
    simp only [φ, hA, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_comp,
      Function.comp_apply]
    split_ifs <;> simp <;> ring
  have hfac : A.map Polynomial.C - (Polynomial.X : Polynomial (PowerSeries R)) • (M.map PowerSeries.C).map Polynomial.C =
      A.map Polynomial.C * (1 + (Polynomial.X : Polynomial (PowerSeries R)) •
        (-(geo M * M.map PowerSeries.C)).map Polynomial.C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.map_neg _ (fun a => map_neg _ a), Matrix.map_mul,
      Matrix.mul_neg, ← Matrix.mul_assoc, hB, Matrix.one_mul, smul_neg, sub_eq_add_neg]
  have hdet : (A.map Polynomial.C).det = Polynomial.C A.det := by
    rw [RingHom.map_det]; rfl
  rw [PowerSeries.derivative_coe, ← Polynomial.eval₂_C_X_eq_coe, ← ht, hφ, Matrix.charpolyRev, RingHom.map_det,
    RingHom.mapMatrix_apply, hent, hfac, Matrix.det_mul, hdet, Polynomial.coeff_C_mul,
    Matrix.coeff_det_one_add_X_smul_one, Matrix.trace_neg, ← Matrix.charpolyRev, coe_charpolyRev]

end CharpolyRevLogDerivative
end G
end PadicSections
