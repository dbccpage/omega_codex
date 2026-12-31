import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace LiftedModelHomExt

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
  (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem a0_hom_ext {S : Type} [CommRing S] (φ ψ : A0k om q κ Fs →+* S)
    (hc : ∀ c, φ (algebraMap (WittLevelRing om q κ)[X] _ (C c)) = ψ (algebraMap (WittLevelRing om q κ)[X] _ (C c)))
    (hy : φ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = ψ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs))) : φ = ψ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
  apply Polynomial.ringHom_ext
  · intro c; exact hc c
  · exact hy

theorem wittLiftAlgebra_hom_ext {S : Type} [CommRing S] (φ ψ : LevelAdjoinRootRing om q κ Fs Fb →+* S)
    (hc : ∀ c, φ (algebraMap (WittLevelRing om q κ) _ c) = ψ (algebraMap (WittLevelRing om q κ) _ c))
    (hy : φ (yk om q κ Fs Fb) = ψ (yk om q κ Fs Fb))
    (ht : φ (levelAdjoinedRoot om q κ Fs Fb) = ψ (levelAdjoinedRoot om q κ Fs Fb)) : φ = ψ := by
  have h0 : φ.comp (AdjoinRoot.of _) = ψ.comp (AdjoinRoot.of _) :=
    a0_hom_ext om q κ Fs _ _ (fun c => hc c) hy
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun h0 a
  · exact ht

theorem lift_eval {L : Type} [CommRing L] [Algebra k L] (φ : A0k om q κ Fs →+* L) (yL : L)
    (hc : ∀ a : k, φ (algebraMap (WittLevelRing om q κ)[X] _ (C (Ideal.Quotient.mk _ (tk om q a)))) =
      algebraMap k L a)
    (hy : φ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yL) (c : k[X]) :
    φ (algebraMap (WittLevelRing om q κ)[X] _ (coefficientwiseWittLift om q κ c)) = aeval yL c := by
  rw [coefficientwiseWittLift, Polynomial.sum, map_sum, map_sum, aeval_def, eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hc]
  rw [yA] at hy
  rw [hy]

theorem eval_liftedPolynomial {L : Type} [CommRing L] [Algebra k L] (φ : A0k om q κ Fs →+* L) (yL : L)
    (hc : ∀ a : k, φ (algebraMap (WittLevelRing om q κ)[X] _ (C (Ideal.Quotient.mk _ (tk om q a)))) =
      algebraMap k L a)
    (hy : φ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yL) (s : L) :
    (LevelPolynomialLift om q κ Fs Fb).eval₂ φ s = (Fb.map (aeval yL).toRingHom).eval s := by
  rw [LevelPolynomialLift, Polynomial.sum, eval₂_finsetSum, eval_map, eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval₂_monomial, lift_eval om q κ Fs φ yL hc hy]
  rfl

theorem map_Eik_eq_inv_Ey {L : Type} [Field L] [Algebra k L] (φ : LevelAdjoinRootRing om q κ Fs Fb →+* L) (yL : L)
    (hc : ∀ a : k, φ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k L a)
    (hy : φ (yk om q κ Fs Fb) = yL) : φ (Eik om q κ Fs Fb) = (LinearFactorProduct₃ yL Fs)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun a : k => (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ}) (tk om q a)))
      (Fs : Set k) := by
    intro a _ b _ hab
    have h1 := congrArg (fun c => φ (algebraMap (WittLevelRing om q κ) _ c)) hab
    simp only [hc] at h1
    exact (algebraMap k L).injective h1
  have key : ∀ ψ : (WittLevelRing om q κ)[X] →+* L, (∀ a : k, ψ (C (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k L a) → ψ X = yL → ψ (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)) = LinearFactorProduct₃ yL Fs := by
    intro ψ h1 h2
    rw [map_mul, map_prod, h2, LinearFactorProduct₃]
    unfold TeichmullerLiftedPoints
    rw [Finset.prod_image hinj]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, h2, h1]
  have hE : φ (AdjoinRoot.of _ (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)))) = LinearFactorProduct₃ yL Fs :=
    key ((φ.comp (AdjoinRoot.of _)).comp (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)))
      (fun a => hc a) hy
  have h1 : Eik om q κ Fs Fb * AdjoinRoot.of _ (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs)
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) = 1 := by
    have h0 : IsLocalization.Away.invSelf (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]) *
        algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)) = 1 := by
      rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _
    rw [Eik, ← map_mul, h0, map_one]
  have h2 := congrArg φ h1
  rw [map_mul, map_one, hE] at h2
  exact eq_inv_of_mul_eq_one_left h2

theorem map_liftedMvPolynomial_eq_aeval {L : Type} [Field L] [Algebra k L] (φ : LevelAdjoinRootRing om q κ Fs Fb →+* L) (yL tL : L)
    (hc : ∀ a : k, φ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k L a)
    (hy : φ (yk om q κ Fs Fb) = yL) (ht : φ (levelAdjoinedRoot om q κ Fs Fb) = tL) (P : MvPolynomial (Fin 3) k) :
    φ (hk om q κ Fs Fb P) = MvPolynomial.aeval ![yL, (LinearFactorProduct₃ yL Fs)⁻¹, tL] P := by
  rw [hk, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, hy, ht,
    map_Eik_eq_inv_Ey om q κ Fs Fb φ yL hc hy]
  simp

end LiftedModelHomExt
end G
end PadicSections
