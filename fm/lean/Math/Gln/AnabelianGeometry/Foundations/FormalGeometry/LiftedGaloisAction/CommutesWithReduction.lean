import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.CommutesWithFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace ActExH

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ActExE

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)} {y th : K}

theorem red_comm {rd1 : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} {rd2 : LevelAdjoinRootRing om q (κ + 1 + 1) Fs Fb →+* K}
    (hker : ∀ a, rd1 a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)})
    (hex1 : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd1 t = de th)
    (hex2 : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb) = 0 ∧ rd2 t = de th)
    (hrM1 : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd1 (LiftedAlgHom hex1 de a) = de (rd1 a))
    (hrM2 : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd2 (LiftedAlgHom hex2 de a) = de (rd2 a))
    (hth1 : rd1 (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) (hth2 : rd2 (levelAdjoinedRoot om q (κ + 1 + 1) Fs Fb) = th)
    (hu : IsUnit (aeval (levelAdjoinedRoot om q (κ + 1 + 1) Fs Fb) (derivative (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb))))
    (r : LevelAdjoinRootRing om q (κ + 1 + 1) Fs Fb →+* LevelAdjoinRootRing om q (κ + 1) Fs Fb) (hr : RedSpec om q (κ + 1) Fs Fb r)
    (hrr : ∀ a, rd1 (r a) = rd2 a)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (a : LevelAdjoinRootRing om q (κ + 1 + 1) Fs Fb) :
    r (LiftedAlgHom hex2 de a) = LiftedAlgHom hex1 de (r a) := by
  set M2 := (LiftedAlgHom hex2 de).toRingHom with hM2
  set M1 := (LiftedAlgHom hex1 de).toRingHom with hM1
  have hof : (r.comp M2).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb)) =
      (M1.comp r).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1 + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1 + 1))[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change r (LiftedAlgHom hex2 de (algebraMap (WittLevelRing om q (κ + 1 + 1)) _ c)) =
        LiftedAlgHom hex1 de (r (algebraMap (WittLevelRing om q (κ + 1 + 1)) (LevelAdjoinRootRing om q (κ + 1 + 1) Fs Fb) c))
      rw [ActExG.M_alg, hr.1 c, ActExG.M_alg]
    · simp only [RingHom.comp_apply]
      change r (LiftedAlgHom hex2 de (yk om q (κ + 1 + 1) Fs Fb)) =
        LiftedAlgHom hex1 de (r (yk om q (κ + 1 + 1) Fs Fb))
      rw [ActExG.M_y, hr.2.1, ActExG.M_y]
  have hth : (r.comp M2) (AdjoinRoot.root _) = (M1.comp r) (AdjoinRoot.root _) := by
    apply ReductionUniqueRoot.uniq_root (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb) ((r.comp M2).comp (AdjoinRoot.of _))
    · rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [hof, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [← Polynomial.hom_eval₂]
      have := hu.map (r.comp M2)
      rwa [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq] at this
    · refine ActExB.isNilpotent_sub_of_reduction_eq hker _ _ ?_
      have e2 : rd2 (AdjoinRoot.root (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb)) = th := hth2
      have er : r (AdjoinRoot.root (LevelPolynomialLift om q (κ + 1 + 1) Fs Fb)) = levelAdjoinedRoot om q (κ + 1) Fs Fb := hr.2.2
      simp only [RingHom.comp_apply, hM1, hM2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hrM1, hrr, hrr, hrM2]
  exact RingHom.congr_fun (AdjoinRoot.ringHom_ext hof hth) a

end ActExH
end G
end PadicSections
