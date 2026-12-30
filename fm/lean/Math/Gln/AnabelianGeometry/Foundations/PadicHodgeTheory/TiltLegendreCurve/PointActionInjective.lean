import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.ActionOnPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Iterate
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.AutomorphismOnPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FrobeniusFixedField
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section TIc
variable {B : Type} [Field B]

theorem map_eval_of_coeff_fixed (R : B →+* B) (q : MvPolynomial (Fin 2) B) (hq : ∀ d, R (q.coeff d) = q.coeff d)
    (x y : B) : R (MvPolynomial.eval ![x, y] q) = MvPolynomial.eval ![R x, R y] q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, hq, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  fin_cases i <;> rfl

theorem legendrePointMap_injective (T : B →+* B) {t : B} (ht : T t = t) (h2 : (2 : B) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Function.Injective (LegendrePointMap₂ T ht h2 h0 h1) := by
  intro P Q e
  rcases PadicSections.G.LtL_TR_A.co_cases P with rfl | ⟨x, y, hP⟩ <;>
    rcases PadicSections.G.LtL_TR_A.co_cases Q with rfl | ⟨x', y', hQ⟩
  · rfl
  · exact absurd e.symm (PadicSections.G.AutomorphismOnCurvePoints.co_ne_zero (legendrePointMap_coordinates T ht h2 h0 h1 hQ))
  · exact absurd e (PadicSections.G.AutomorphismOnCurvePoints.co_ne_zero (legendrePointMap_coordinates T ht h2 h0 h1 hP))
  · have c1 := legendrePointMap_coordinates T ht h2 h0 h1 hP
    rw [e] at c1
    obtain ⟨ex, ey⟩ := PadicSections.G.AutomorphismOnCurvePoints.co_unique c1 (legendrePointMap_coordinates T ht h2 h0 h1 hQ)
    rw [T.injective ex, T.injective ey] at hP
    exact PadicSections.G.AutomorphismOnCurvePoints.co_eq hP hQ

end TIc
end PadicSections.G.LocalCurveModels
