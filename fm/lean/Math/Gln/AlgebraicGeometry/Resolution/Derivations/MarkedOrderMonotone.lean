import Mathlib
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.ControlledTransformOrderBound
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem isLocallyNoetherian_of_smooth_over_field (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem smooth_proj_comp_and_orderAt_ctrlIdeal_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupData X)
    (hd : d.IsMarked p I m E) (hI : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), orderAt (d.ctrlIdeal I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [BlowupData.proj_zero]
        infer_instance
      · intro x
        rw [BlowupData.ctrlIdeal_zero, orderAt_comap_of_isOpenImmersion]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨ihsm, ihord⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := ihsm
      have hπ : IsBlowup (d.map s) (d.center s) := d.isBlowup s hs'
      have hsnc : CoordinatesDef1 (d.proj s ≫ p) (d.center s) (d.bdry E s) := hd.markedOrderReductionField1 s hs'
      have hsm1 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [BlowupData.proj_succ, Category.assoc]
        exact smooth_comp_of_isBlowup hsnc hπ
      refine ⟨hsm1, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := hsm1
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        isLocallyNoetherian_of_smooth_over_field k (d.proj (s + 1) ≫ p)
      have hIle : d.ctrlIdeal I m s ≤ (d.center s) ^ m :=
        derivations_lemma2 (d.proj s ≫ p) (d.center s) (d.ctrlIdeal I m s) (d.bdry E s)
          hsnc m (hd.center_order s hs')
      have hEq : d.ctrlIdeal I m (s + 1)
          = controlledTransform (d.map s) (d.center s) (d.ctrlIdeal I m s) m hπ hIle :=
        eq_controlledTransform (d.map s) (d.center s) (d.ctrlIdeal I m s) m hπ hIle
          (d.ctrlIdeal I m (s + 1)) (d.pow_mul_ctrlIdeal_succ I m s (hd.divisible s hs'))
      intro x
      rw [hEq]
      exact orderAt_controlledTransform_le_of_forall k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.bdry E s) hsnc hπ (d.ctrlIdeal I m s) m hIle ihord x

theorem orderAt_ctrlIdeal_le (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupData X)
    (hd : d.IsMarked p I m E) (hI : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    orderAt (d.ctrlIdeal I m t) x ≤ (m : ℕ∞) :=
  (smooth_proj_comp_and_orderAt_ctrlIdeal_le k p I m E d hd hI t ht).2 x

end Hironaka
