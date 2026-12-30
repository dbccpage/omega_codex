import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace J

variable {Om F : Type*} [Field Om] [Field F] [Algebra Om F] (O : ValuationSubring Om)

def CoeffReductionToFractionField : O[X] →+* FractionRing (IsLocalRing.ResidueField O)[X] :=
  (algebraMap _ _).comp (mapRingHom (IsLocalRing.residue O))

def ReducedQuadratic (fO : O[X]) : (FractionRing (IsLocalRing.ResidueField O)[X])[X] :=
  X ^ 2 - C (CoeffReductionToFractionField O fO)

def EvalAtCoordinates₂ (x y : F) : O[X][X] →+* F :=
  eval₂RingHom (eval₂RingHom ((algebraMap Om F).comp (algebraMap O Om)) x) y

def ReductionToAdjoinRoot (fO : O[X]) : O[X][X] →+* AdjoinRoot (ReducedQuadratic O fO) :=
  eval₂RingHom ((AdjoinRoot.of _).comp (CoeffReductionToFractionField O)) (AdjoinRoot.root _)

theorem evalRingHom_comp_eq_aeval_map (x : F) (p : O[X]) :
    eval₂ ((algebraMap Om F).comp (algebraMap O Om)) x p = aeval x (p.map (algebraMap O Om)) := by
  rw [aeval_def, eval₂_map]

theorem evalAtCoordinates_X_sq_sub_C (fO : O[X]) (x y : F) (hy : y ^ 2 = aeval x (fO.map (algebraMap O Om))) :
    EvalAtCoordinates₂ O x y (X ^ 2 - C fO) = 0 := by
  rw [EvalAtCoordinates₂, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom,
    evalRingHom_comp_eq_aeval_map, hy, sub_self]

theorem reductionToAdjoinRoot_X_sq_sub_C (fO : O[X]) : ReductionToAdjoinRoot O fO (X ^ 2 - C fO) = 0 := by
  have h := AdjoinRoot.eval₂_root (ReducedQuadratic O fO)
  rw [ReducedQuadratic, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [ReductionToAdjoinRoot, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply]
  exact h

theorem coeffReduction_eq_zero_of_linear_relation (fO : O[X]) (x y : F) (htr : Transcendental Om x)
    (hy : y ^ 2 = aeval x (fO.map (algebraMap O Om)))
    (hns : ∀ b : FractionRing (IsLocalRing.ResidueField O)[X], b ^ 2 ≠ CoeffReductionToFractionField O fO)
    (a b : O[X]) (hab : aeval x (a.map (algebraMap O Om)) + aeval x (b.map (algebraMap O Om)) * y = 0) :
    CoeffReductionToFractionField O a = 0 ∧ CoeffReductionToFractionField O b = 0 := by
  have hsq : aeval x ((a ^ 2 - b ^ 2 * fO).map (algebraMap O Om)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_sub,
      map_mul, map_pow, map_pow, ← hy]
    linear_combination (aeval x (a.map (algebraMap O Om)) -
      aeval x (b.map (algebraMap O Om)) * y) * hab
  have h0 : a ^ 2 - b ^ 2 * fO = 0 := by
    have h1 := (transcendental_iff.mp htr) _ hsq
    have h2 : (a ^ 2 - b ^ 2 * fO).map (algebraMap O Om) = (0 : O[X]).map (algebraMap O Om) := by
      rw [h1, Polynomial.map_zero]
    exact Polynomial.map_injective _ (fun u v h => Subtype.ext h) h2
  have hs : CoeffReductionToFractionField O a ^ 2 = CoeffReductionToFractionField O b ^ 2 * CoeffReductionToFractionField O fO := by
    have h3 := congrArg (CoeffReductionToFractionField O) h0
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at h3
    linear_combination h3
  have hb : CoeffReductionToFractionField O b = 0 := by
    by_contra hb
    apply hns (CoeffReductionToFractionField O a / CoeffReductionToFractionField O b)
    rw [div_pow, hs]; field_simp
  refine ⟨?_, hb⟩
  rw [hb] at hs
  simpa using hs

theorem reductionToAdjoinRoot_eq_zero_of_eval_eq_zero (fO : O[X]) (x y : F) (htr : Transcendental Om x)
    (hy : y ^ 2 = aeval x (fO.map (algebraMap O Om)))
    (hns : ∀ b : FractionRing (IsLocalRing.ResidueField O)[X], b ^ 2 ≠ CoeffReductionToFractionField O fO)
    (P : O[X][X]) (hP : EvalAtCoordinates₂ O x y P = 0) : ReductionToAdjoinRoot O fO P = 0 := by
  have hmon : (X ^ 2 - C fO : O[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdiv := modByMonic_add_div P (X ^ 2 - C fO)
  have hne : (X ^ 2 - C fO : O[X][X]) ≠ 1 := by
    intro h1; have h2 := congrArg natDegree h1
    rw [natDegree_X_pow_sub_C, natDegree_one] at h2; omega
  have hdeg : (P %ₘ (X ^ 2 - C fO)).natDegree ≤ 1 := by
    have h4 := natDegree_modByMonic_lt P hmon hne
    rw [natDegree_X_pow_sub_C] at h4; omega
  have hlin := eq_X_add_C_of_natDegree_le_one hdeg
  rw [← hdiv, map_add, map_mul, evalAtCoordinates_X_sq_sub_C O fO x y hy, zero_mul, add_zero, hlin] at hP
  rw [← hdiv, map_add, map_mul, reductionToAdjoinRoot_X_sq_sub_C O fO, zero_mul, add_zero, hlin]
  have hab : aeval x (((P %ₘ (X ^ 2 - C fO)).coeff 0).map (algebraMap O Om)) +
      aeval x (((P %ₘ (X ^ 2 - C fO)).coeff 1).map (algebraMap O Om)) * y = 0 := by
    rw [EvalAtCoordinates₂, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X,
      coe_eval₂RingHom, evalRingHom_comp_eq_aeval_map, evalRingHom_comp_eq_aeval_map] at hP
    linear_combination hP
  obtain ⟨ha, hb⟩ := coeffReduction_eq_zero_of_linear_relation O fO x y htr hy hns _ _ hab
  rw [ReductionToAdjoinRoot, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X,
    RingHom.comp_apply, RingHom.comp_apply, ha, hb, map_zero, zero_mul, zero_add]

end J
end PadicSections

end
