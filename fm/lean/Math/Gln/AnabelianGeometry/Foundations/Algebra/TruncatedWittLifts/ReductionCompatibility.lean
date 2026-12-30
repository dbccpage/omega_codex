import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace LiftedPolynomialReduction

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem reductionOfLiftedPolynomial_holds : GeoOfGalS.ReductionOfLiftedPolynomial := by
  intro p _ k K _ _ _ om q κ Fs Fb y th rd hy hth hc P
  classical
  have hinj : Set.InjOn (fun a : k => (Ideal.Quotient.mk _ (tk om q a) : WittLevelRing om q κ)) (Fs : Set k) := by
    intro a _ b _ hab
    have h := congrArg (fun c => rd (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) c)) hab
    simp only [hc] at h
    exact (algebraMap k K).injective h
  have hof : ∀ c : WittLevelRing om q κ, AdjoinRoot.of _ (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C c)) =
      algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) c := fun c => rfl
  have hE1 : rd (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)))) = LinearFactorProduct₃ y Fs := by
    rw [map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    have hpr : ∏ x ∈ TeichmullerLiftedPoints om q κ Fs, rd (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)
        (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X - C x))) = ∏ a ∈ Fs, (y - algebraMap k K a) := by
      calc _ = ∏ x ∈ Fs.image (fun a : k => (Ideal.Quotient.mk _ (tk om q a) : WittLevelRing om q κ)),
            rd (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X - C x))) := rfl
        _ = _ := by
          rw [Finset.prod_image hinj]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [map_sub, map_sub, map_sub, hof, hc, ← hy]
          rfl
    rw [hpr]
    unfold LinearFactorProduct₃
    congr 1
  have hE2 : Eik om q κ Fs Fb * AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) = 1 := by
    have h0 : algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)) *
        IsLocalization.Away.invSelf (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]) = 1 :=
      IsLocalization.Away.mul_invSelf _
    unfold Eik
    rw [mul_comm]
    exact (map_mul (AdjoinRoot.of _) _ _).symm.trans ((congrArg _ h0).trans (map_one _))
  have hE : rd (Eik om q κ Fs Fb) = (LinearFactorProduct₃ y Fs)⁻¹ := by
    have h := congrArg rd hE2
    rw [map_mul, map_one, hE1] at h
    exact eq_inv_of_mul_eq_one_left h
  unfold hk
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, map_mul, map_mul, map_pow, map_pow, map_pow, hy, hth, hE, Fin.prod_univ_three]
  simp

end LiftedPolynomialReduction
end G
end PadicSections
