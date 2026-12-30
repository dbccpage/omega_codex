import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.ReductionOfFrobenius
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.IntegralClosureStable

noncomputable section

namespace PadicSections
namespace G
namespace ActExE

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} {y th : K}

def tt (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) : LevelAdjoinRootRing om q (κ + 1) Fs Fb :=
  Classical.choose (hex de)

def LiftedAlgHom (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    LevelAdjoinRootRing om q (κ + 1) Fs Fb →ₐ[A0k om q (κ + 1) Fs] LevelAdjoinRootRing om q (κ + 1) Fs Fb :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (tt hex de) (by
    have h := (Classical.choose_spec (hex de)).1
    rwa [aeval_def] at h)

theorem tt_spec (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) : rd (tt hex de) = de th :=
  (Classical.choose_spec (hex de)).2

theorem tt_root (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) : aeval (tt hex de) (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 :=
  (Classical.choose_spec (hex de)).1

theorem liftedEndomorphism_root (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    LiftedAlgHom hex de (AdjoinRoot.root _) = tt hex de :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem liftedEndomorphism_of (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (c : A0k om q (κ + 1) Fs) :
    LiftedAlgHom hex de (AdjoinRoot.of _ c) = AdjoinRoot.of _ c := by
  have := (LiftedAlgHom hex de).commutes c
  rwa [AdjoinRoot.algebraMap_eq] at this

theorem fix0 [Finite k] (hq : q = Nat.card k) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (c : A0k om q (κ + 1) Fs) :
    de (rd (AdjoinRoot.of _ c)) = rd (AdjoinRoot.of _ c) := by
  have h : ((de : K →+* K).comp (rd.comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)))) =
      rd.comp (AdjoinRoot.of _) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change de (rd (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c)) =
        rd (algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c)
      obtain ⟨a, ha⟩ := ActExB2.const_fix hq hker ht c
      rw [← ha]
      exact ActExC.fix_k de a
    · simp only [RingHom.comp_apply]
      change de (rd (yk om q (κ + 1) Fs Fb)) = rd (yk om q (κ + 1) Fs Fb)
      rw [hy]
      exact ActExC.fix_y de
  exact RingHom.congr_fun h c

theorem reduction_liftedEndomorphism [Finite k] (hq : q = Nat.card k) (hy : rd (yk om q (κ + 1) Fs Fb) = y)
    (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th)
    (ht : ∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    rd (LiftedAlgHom hex de a) = de (rd a) := by
  have h : rd.comp (LiftedAlgHom hex de : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q (κ + 1) Fs Fb) =
      (de : K →+* K).comp rd := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [liftedEndomorphism_of, fix0 hq hy ht hker de c]
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [liftedEndomorphism_root, tt_spec]
      change de th = de (rd (levelAdjoinedRoot om q (κ + 1) Fs Fb))
      rw [hth]
  exact RingHom.congr_fun h a

end ActExE
end G
end PadicSections
