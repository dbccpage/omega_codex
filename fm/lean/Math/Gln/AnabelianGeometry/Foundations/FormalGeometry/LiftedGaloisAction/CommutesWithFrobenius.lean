import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.LiftedEndomorphism
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.ReductionOfFrobenius
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.SimpleRootUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace ActExG

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ActExE

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)} {y th : K}

theorem M_alg {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (c : WittLevelRing om q (κ + 1)) :
    LiftedAlgHom hex de (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c) =
      algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c :=
  AlgHom.commutes ((LiftedAlgHom hex de).restrictScalars (WittLevelRing om q (κ + 1))) c

theorem M_y {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    LiftedAlgHom hex de (yk om q (κ + 1) Fs Fb) = yk om q (κ + 1) Fs Fb := by
  unfold yk
  exact liftedEndomorphism_of hex de _

theorem frobeniusLift_comm_liftedEndomorphism [Finite k] [CharP k p] (hq : q = Nat.card k) {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K}
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (hrM : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd (LiftedAlgHom hex de a) = de (rd a))
    (hu : IsUnit (aeval (levelAdjoinedRoot om q (κ + 1) Fs Fb) (derivative (LevelPolynomialLift om q (κ + 1) Fs Fb))))
    (si : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q (κ + 1) Fs Fb) (hs : IsFrobeniusLift om q (κ + 1) Fs Fb si)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    LiftedAlgHom hex de (si a) = si (LiftedAlgHom hex de a) := by
  set M : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q (κ + 1) Fs Fb := (LiftedAlgHom hex de).toRingHom with hM
  have hof : (M.comp si).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)) =
      (si.comp M).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change LiftedAlgHom hex de (si (algebraMap (WittLevelRing om q (κ + 1)) _ c)) =
        si (LiftedAlgHom hex de (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c))
      rw [hs.1 c, M_alg, hs.1 c]
    · simp only [RingHom.comp_apply]
      change LiftedAlgHom hex de (si (yk om q (κ + 1) Fs Fb)) = si (LiftedAlgHom hex de (yk om q (κ + 1) Fs Fb))
      rw [hs.2.1, map_pow, M_y, hs.2.1]
  have hth : (M.comp si) (AdjoinRoot.root _) = (si.comp M) (AdjoinRoot.root _) := by
    apply ReductionUniqueRoot.uniq_root (LevelPolynomialLift om q (κ + 1) Fs Fb) ((M.comp si).comp (AdjoinRoot.of _))
    · rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [hof, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [← Polynomial.hom_eval₂]
      have := hu.map (M.comp si)
      rwa [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq] at this
    · refine ActExB.isNilpotent_sub_of_reduction_eq hker _ _ ?_
      simp only [RingHom.comp_apply, hM, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ActExB2.reduction_frobeniusLift_eq_pow hq hker ht si hs, hrM, hrM, ActExB2.reduction_frobeniusLift_eq_pow hq hker ht si hs, map_pow]
  exact RingHom.congr_fun (AdjoinRoot.ringHom_ext hof hth) a

end ActExG
end G
end PadicSections
