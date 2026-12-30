import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.AffineSpaceCoordinates
import Gln.AlgebraicGeometry.Resolution.Descent.AffineSpaceProduct
import Gln.AlgebraicGeometry.Resolution.Descent.GraphSubstitution
import Gln.AlgebraicGeometry.Resolution.Descent.PolyGlobalDict
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def blockRename (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem blockRename_C (k : Type u) [Field k] (M n : ℕ) (c : k) :
    blockRename k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [blockRename]

theorem blockRename_X (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    blockRename k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [blockRename]

private theorem pderiv_inr_X_inl (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem pderiv_inr_blockRename (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (blockRename k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [blockRename_C]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, blockRename_X, MvPolynomial.pderiv_mul, hq, pderiv_inr_X_inl]
    simp

private theorem projFst_appTop_struct (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (projFst k M n).appTop ((affineSpaceIdxStruct k (ULift.{u} (Fin M))).appTop y) =
      (affineSpaceIdxStruct k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((projFst k M n) ≫ affineSpaceIdxStruct k (ULift.{u} (Fin M))).appTop y
      = (affineSpaceIdxStruct k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [projFst_over]
  exact h2

private theorem projFst_appTop_mvPolyGamma_C (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (projFst k M n).appTop (mvPolyGamma k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [mvPolyGamma_C, mvPolyGamma_C, projFst_appTop_struct]

private theorem projFst_appTop_mvPolyGamma_X (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (projFst k M n).appTop (mvPolyGamma k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem mvPolyGamma_symm_projFst_appTop (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((projFst k M n).appTop (mvPolyGamma k (ULift.{u} (Fin M)) p)) =
      blockRename k M n p := by
  have key :
      ((mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((projFst k M n).appTop).hom).comp
            ((mvPolyGamma k (ULift.{u} (Fin M))).toRingHom))
        = blockRename k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((projFst k M n).appTop
            (mvPolyGamma k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = blockRename k M n (MvPolynomial.C c)
      rw [projFst_appTop_mvPolyGamma_C, RingEquiv.symm_apply_apply, blockRename_C]
    · intro a
      show (mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((projFst k M n).appTop
            (mvPolyGamma k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = blockRename k M n (MvPolynomial.X a)
      rw [projFst_appTop_mvPolyGamma_X, RingEquiv.symm_apply_apply]
      simp [blockRename]
  exact RingHom.congr_fun key p

theorem mvPolyGamma_symm_comp_substHom (k : Type u) [Field k] (M n : ℕ) :
    ((mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (substHom k M n) =
      MvPolynomial.eval₂Hom
        ((blockRename k M n).comp ((mvPolyGamma k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := mvPolyGamma_symm_projFst_appTop k M n
      ((mvPolyGamma k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem mvPolyGamma_symm_substHom (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    (mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm (substHom k M n p) =
      MvPolynomial.eval₂
        ((blockRename k M n).comp ((mvPolyGamma k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (mvPolyGamma_symm_comp_substHom k M n) p

private theorem pderiv_inr_eval₂_X_inr (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem pderiv_mvPolyGamma_symm_substHom (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(affineSpaceIdx k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm (substHom k M n p)) =
      (mvPolyGamma k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (substHom k M n (MvPolynomial.pderiv i p)) := by
  rw [mvPolyGamma_symm_substHom, mvPolyGamma_symm_substHom]
  refine pderiv_inr_eval₂_X_inr k M n
    ((blockRename k M n).comp ((mvPolyGamma k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact pderiv_inr_blockRename k M n i _

end Hironaka

end
