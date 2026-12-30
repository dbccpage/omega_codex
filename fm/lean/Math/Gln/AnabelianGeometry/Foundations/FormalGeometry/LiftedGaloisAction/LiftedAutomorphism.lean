import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.LiftedEndomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ActExF

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel ActExE

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} {y th : K}

theorem M_one (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th) (huniq : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd x = de th → rd x' = rd x → x = x') : LiftedAlgHom hex 1 = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  rw [liftedEndomorphism_root, AlgHom.id_apply]
  have hth' : rd (AdjoinRoot.root (LevelPolynomialLift om q (κ + 1) Fs Fb)) = th := hth
  symm
  refine huniq 1 _ _ ?_ (tt_root hex 1) ?_ ?_
  · rw [aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  · rw [hth', AlgEquiv.one_apply]
  · rw [tt_spec, AlgEquiv.one_apply, hth']

theorem M_mul (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th) (hrM : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd (ActExE.LiftedAlgHom hex de a) = de (rd a)) (huniq : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd x = de th → rd x' = rd x → x = x')
    (de1 de2 : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    LiftedAlgHom hex (de1 * de2) = (LiftedAlgHom hex de1).comp (LiftedAlgHom hex de2) := by
  apply AdjoinRoot.algHom_ext
  rw [liftedEndomorphism_root, AlgHom.comp_apply, liftedEndomorphism_root]
  refine huniq (de1 * de2) _ _ (tt_root hex _) ?_ (tt_spec hex _) ?_
  · rw [Polynomial.aeval_algHom_apply, tt_root, map_zero]
  · rw [hrM, tt_spec, tt_spec, AlgEquiv.mul_apply]

def LiftedAlgEquiv (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th) (hrM : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd (ActExE.LiftedAlgHom hex de a) = de (rd a)) (huniq : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd x = de th → rd x' = rd x → x = x')
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) :
    LevelAdjoinRootRing om q (κ + 1) Fs Fb ≃ₐ[WittLevelRing om q (κ + 1)] LevelAdjoinRootRing om q (κ + 1) Fs Fb :=
  AlgEquiv.ofAlgHom ((LiftedAlgHom hex de).restrictScalars (WittLevelRing om q (κ + 1)))
    ((LiftedAlgHom hex de⁻¹).restrictScalars (WittLevelRing om q (κ + 1)))
    (AlgHom.ext fun a => by
      change LiftedAlgHom hex de (LiftedAlgHom hex de⁻¹ a) = a
      have h := DFunLike.congr_fun (M_mul hex hrM huniq de de⁻¹) a
      rw [mul_inv_cancel, M_one hth hex huniq] at h
      exact h.symm)
    (AlgHom.ext fun a => by
      change LiftedAlgHom hex de⁻¹ (LiftedAlgHom hex de a) = a
      have h := DFunLike.congr_fun (M_mul hex hrM huniq de⁻¹ de) a
      rw [inv_mul_cancel, M_one hth hex huniq] at h
      exact h.symm)

def liftedGaloisAction₂ (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th) (hrM : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd (ActExE.LiftedAlgHom hex de a) = de (rd a)) (huniq : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd x = de th → rd x' = rd x → x = x') :
    (K ≃ₐ[IntermediateField.adjoin k {y}] K) →*
      (LevelAdjoinRootRing om q (κ + 1) Fs Fb ≃ₐ[WittLevelRing om q (κ + 1)] LevelAdjoinRootRing om q (κ + 1) Fs Fb) where
  toFun := LiftedAlgEquiv hth hex hrM huniq
  map_one' := AlgEquiv.ext fun a => by
    change LiftedAlgHom hex 1 a = a
    exact DFunLike.congr_fun (M_one hth hex huniq) a
  map_mul' d1 d2 := AlgEquiv.ext fun a => by
    change LiftedAlgHom hex (d1 * d2) a = LiftedAlgHom hex d1 (LiftedAlgHom hex d2 a)
    exact DFunLike.congr_fun (M_mul hex hrM huniq d1 d2) a

theorem liftedGaloisAction_apply (hth : rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th) (hrM : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a, rd (ActExE.LiftedAlgHom hex de a) = de (rd a)) (huniq : ∀ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd x = de th → rd x' = rd x → x = x')
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb) :
    liftedGaloisAction₂ hth hex hrM huniq de a = LiftedAlgHom hex de a := rfl

end ActExF
end G
end PadicSections
