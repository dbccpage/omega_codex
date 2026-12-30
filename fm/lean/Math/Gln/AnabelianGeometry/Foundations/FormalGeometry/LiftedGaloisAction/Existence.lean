import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.RootLifting
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.LiftedAutomorphism
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.CommutesWithReduction

noncomputable section

namespace PadicSections
namespace G
namespace ActionExistence

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem sub0 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : Subsingleton (LevelAdjoinRootRing om q 0 Fs Fb) := by
  have h1 : (1 : WittLevelRing om q 0) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    simp
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (algebraMap (WittLevelRing om q 0) (LevelAdjoinRootRing om q 0 Fs Fb)), ← h1, map_one]

theorem action_exists : PadicSections.G.GeoOfGalS.ActEx := by
  intro p _ k K _ _ _ _ _ _hK y Fs th Fb hMD om _ q _ hq hf rd hrr hy hth ht hker hrange
  have hex : ∀ κ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K),
      ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd κ t = de th := fun κ =>
    ActExD.root_ex hMD (hy κ) (hth κ) (ht κ) (hker κ) (hrange κ)
  have huniq : ∀ κ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (x x' : LevelAdjoinRootRing om q (κ + 1) Fs Fb),
      aeval x (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 → aeval x' (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 →
      rd κ x = de th → rd κ x' = rd κ x → x = x' := fun κ de x x' h1 h2 h3 h4 =>
    ActExD.root_uniq hMD (hy κ) (hth κ) (ht κ) (hker κ) (hrange κ) de x x' h1 h2 h3 h4
  have hrM : ∀ κ (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) a,
      rd κ (ActExE.LiftedAlgHom (hex κ) de a) = de (rd κ a) := fun κ =>
    ActExE.reduction_liftedEndomorphism hq (hy κ) (hth κ) (ht κ) (hker κ) (hex κ)
  have hu : ∀ κ, IsUnit (aeval (levelAdjoinedRoot om q (κ + 1) Fs Fb) (derivative (LevelPolynomialLift om q (κ + 1) Fs Fb))) :=
    fun κ => ActExD.unit_at hMD (hy κ) (hth κ) (ht κ) (hker κ) (hrange κ) 1 _
      (by rw [AlgEquiv.one_apply]; exact hth κ)
  let act : ∀ κ, (K ≃ₐ[IntermediateField.adjoin k {y}] K) →*
      (LevelAdjoinRootRing om q κ Fs Fb ≃ₐ[WittLevelRing om q κ] LevelAdjoinRootRing om q κ Fs Fb) := fun κ =>
    Nat.casesOn (motive := fun κ => (K ≃ₐ[IntermediateField.adjoin k {y}] K) →*
      (LevelAdjoinRootRing om q κ Fs Fb ≃ₐ[WittLevelRing om q κ] LevelAdjoinRootRing om q κ Fs Fb)) κ 1
      (fun κ => ActExF.liftedGaloisAction₂ (hth κ) (hex κ) (hrM κ) (huniq κ))
  refine ⟨act, fun κ de => ⟨?_, ?_, ?_, ?_⟩⟩
  · change ActExE.LiftedAlgHom (hex κ) de (yk om q (κ + 1) Fs Fb) = _
    exact ActExG.M_y (hex κ) de
  · intro a
    change ActExE.LiftedAlgHom (hex κ) de ((LevelFrobeniusLiftData om hf (κ + 1)).si a) =
      (LevelFrobeniusLiftData om hf (κ + 1)).si (ActExE.LiftedAlgHom (hex κ) de a)
    exact ActExG.frobeniusLift_comm_liftedEndomorphism hq (hker κ) (ht κ) (hex κ) (hrM κ) (hu κ) _
      (Classical.choose_spec (hf.1 (κ + 1))).1 de a
  · intro a
    change rd κ (ActExE.LiftedAlgHom (hex κ) de a) = _
    exact hrM κ de a
  · intro a
    cases κ with
    | zero =>
      have := sub0 om q Fs Fb
      exact Subsingleton.elim _ _
    | succ κ =>
      change Classical.choose (hf.2 (κ + 1)) (ActExE.LiftedAlgHom (hex (κ + 1)) de a) =
        ActExE.LiftedAlgHom (hex κ) de (Classical.choose (hf.2 (κ + 1)) a)
      exact ActExH.red_comm (hker κ) (hex κ) (hex (κ + 1)) (hrM κ) (hrM (κ + 1)) (hth κ)
        (hth (κ + 1)) (hu (κ + 1)) _ (Classical.choose_spec (hf.2 (κ + 1))) (hrr κ) de a

end ActionExistence
end G
end PadicSections
