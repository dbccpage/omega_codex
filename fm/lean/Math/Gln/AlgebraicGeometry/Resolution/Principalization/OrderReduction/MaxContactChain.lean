import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def MaxContactControlledStep : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      CoordinatesDef1 p Z E → IsBlowup π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        (maxContactIdeal k p A μ).comap π ≤
          exceptionalIdeal π Z * maxContactIdeal k (π ≫ p) A₁ μ

theorem smooth_structMap_comp {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : MarkedBlowupSeq q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.structMap i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.structMap 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [BlowupSeq.structMap_zero]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.structMap (j + 1) ≫ q = u.blowupMap j ≫ (u.structMap j ≫ q) := by
      rw [BlowupSeq.structMap_succ, Category.assoc]
    rw [hsucc]
    exact smooth_comp_of_isBlowup (u.markedOrderReductionField1 j hj) (u.isBlowup_blowupMap j hj)

private theorem le_pow_one_of_le {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem maxContactIdeal_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    maxContactIdeal k p I m = maxContactIdeal k p' J m := by
  subst hp
  subst hI
  rfl

namespace MarkedBlowupSeq

def weakTransformOne {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSeq q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.obj (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.obj (i + 1)) := hN (i + 1) hi
  controlledTransform (u.blowupMap i) (u.center i) b 1 (u.isBlowup_blowupMap i hi)
    (le_pow_one_of_le hb)

theorem exceptionalIdeal_mul_weakTransformOne {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSeq q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj i).IdealSheafData) (hb : b ≤ u.center i) :
    exceptionalIdeal (u.blowupMap i) (u.center i) * u.weakTransformOne hN i hi b hb =
      b.comap (u.blowupMap i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj (i + 1)) := hN (i + 1) hi
  have h := controlledTransform_spec (u.blowupMap i) (u.center i) b 1
    (u.isBlowup_blowupMap i hi) (le_pow_one_of_le hb)
  rw [pow_one] at h
  exact h

theorem weakTransformOne_unique {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : MarkedBlowupSeq q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj j))
    (i : ℕ) (hi : i < u.length) (b : (u.obj i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.obj (i + 1)).IdealSheafData)
    (hc : exceptionalIdeal (u.blowupMap i) (u.center i) * c = b.comap (u.blowupMap i)) :
    c = u.weakTransformOne hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj (i + 1)) := hN (i + 1) hi
  have h : exceptionalIdeal (u.blowupMap i) (u.center i) ^ 1 * c = b.comap (u.blowupMap i) := by
    rw [pow_one]; exact hc
  exact eq_controlledTransform (u.blowupMap i) (u.center i) b 1 (u.isBlowup_blowupMap i hi)
    (le_pow_one_of_le hb) c h

theorem weakTransformOne_le_maxContactIdeal {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (hstep : MaxContactControlledStep.{u})
    (u : MarkedBlowupSeq q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.structMap i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structMap i ≫ q)]
    [AlgebraicGeometry.Smooth (u.structMap (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.structMap (i + 1) ≫ q)]
    (b : (u.obj i).IdealSheafData) (hb : b ≤ u.center i)
    (hbm : b ≤ maxContactIdeal k (u.structMap i ≫ q) (u.ideal i) μ) :
    u.weakTransformOne hN i hi b hb ≤
      maxContactIdeal k (u.structMap (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.obj (i + 1)) := hN (i + 1) hi
  have hassoc : u.blowupMap i ≫ (u.structMap i ≫ q) = u.structMap (i + 1) ≫ q := by
    rw [← Category.assoc, ← BlowupSeq.structMap_succ]
  have : AlgebraicGeometry.Smooth (u.blowupMap i ≫ (u.structMap i ≫ q)) := by
    rw [hassoc]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.blowupMap i ≫ (u.structMap i ≫ q)) := by
    rw [hassoc]; infer_instance
  have hAle : u.ideal i ≤ u.center i ^ μ :=
    derivations_lemma2 (u.structMap i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.markedOrderReductionField1 i hi) μ (u.center_order i hi)
  have hstep' := hstep k (u.obj i) (u.obj (i + 1)) (u.structMap i ≫ q) (u.blowupMap i)
    (u.center i) (u.boundary i) (u.markedOrderReductionField1 i hi) (u.isBlowup_blowupMap i hi)
    (u.ideal i) μ hμ hAle (u.ideal (i + 1)) (u.ideal_succ i hi)
  have hM : maxContactIdeal k (u.blowupMap i ≫ (u.structMap i ≫ q)) (u.ideal (i + 1)) μ =
      maxContactIdeal k (u.structMap (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    maxContactIdeal_congr _ _ hassoc _ _ rfl μ
  rw [hM] at hstep'
  have h1 : exceptionalIdeal (u.blowupMap i) (u.center i) * u.weakTransformOne hN i hi b hb =
      b.comap (u.blowupMap i) := exceptionalIdeal_mul_weakTransformOne u hN i hi b hb
  have hF : IsEffectiveCartier (exceptionalIdeal (u.blowupMap i) (u.center i)) :=
    ((isSmoothDivisor_iff (u.blowupMap i ≫ (u.structMap i ≫ q)) _).1
      (isSmoothDivisor_exceptionalIdeal (u.markedOrderReductionField1 i hi) (u.isBlowup_blowupMap i hi))).1
  refine hF.le_of_mul_le_mul ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.blowupMap i) hbm) hstep'

end MarkedBlowupSeq

private def chainIdeal {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSeq q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj i)) :
    ∀ i : ℕ, (u.obj i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.obj j).IdealSheafData)
    ((maxContactIdeal k q A' μ).comap u.isoZero.hom)
    (fun j cj =>
      if h : j + 1 ≤ u.length then
        @idealSheafQuotient (u.obj (j + 1)) (hN (j + 1) h) (cj.comap (u.blowupMap j))
          (exceptionalIdeal (u.blowupMap j) (u.center j))
      else ⊤) i

private theorem chainIdeal_succ {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSeq q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.obj i)) (i : ℕ) :
    chainIdeal u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @idealSheafQuotient (u.obj (i + 1)) (hN (i + 1) h)
          ((chainIdeal u hN i).comap (u.blowupMap i))
          (exceptionalIdeal (u.blowupMap i) (u.center i))
      else ⊤ := rfl

private def contactAt {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : MarkedBlowupSeq q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.obj i).IdealSheafData :=
  haveI := smooth_structMap_comp u i hi
  maxContactIdeal k (u.structMap i ≫ q) (u.ideal i) μ

theorem maxContactControlledChain_of_step (h : MaxContactControlledStep.{u}) :
    MaxContactControlledChain.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN descentField1
  have sm : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.structMap i ≫ q) :=
    fun i hi => smooth_structMap_comp u i hi
  have hcart : ∀ i : ℕ, i < u.length →
      IsEffectiveCartier (exceptionalIdeal (u.blowupMap i) (u.center i)) := by
    intro i hi
    have := sm i hi.le
    exact ((isSmoothDivisor_iff (u.blowupMap i ≫ (u.structMap i ≫ q)) _).1
      (isSmoothDivisor_exceptionalIdeal (u.markedOrderReductionField1 i hi) (u.isBlowup_blowupMap i hi))).1
  have hcen' : ∀ i : ℕ, (hi : i < u.length) →
      chainIdeal u hN i ≤ contactAt u i hi.le → chainIdeal u hN i ≤ u.center i := by
    intro i hi hM
    have := sm i hi.le
    refine descentField1 i hi (chainIdeal u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.obj i))) ⊆ coSupport (u.ideal i) μ :=
      u.center_order i hi
    have h2 : (((contactAt u i hi.le).support : Set ↥(u.obj i))) = coSupport (u.ideal i) μ := by
      show (((maxContactIdeal k (u.structMap i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.obj i))) = _
      rw [maxContactIdeal_eq]
      exact support_derivIdealSheafIter_eq_coSupport k (u.structMap i ≫ q) (u.ideal i) hμ
    have h3 : (((contactAt u i hi.le).support : Set ↥(u.obj i))) ⊆
        (((chainIdeal u hN i).support : Set ↥(u.obj i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → chainIdeal u hN i ≤ u.center i →
      exceptionalIdeal (u.blowupMap i) (u.center i) * chainIdeal u hN (i + 1) =
        (chainIdeal u hN i).comap (u.blowupMap i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.obj (i + 1)) := hN (i + 1) hi'
    have hI : (chainIdeal u hN i).comap (u.blowupMap i) ≤
        exceptionalIdeal (u.blowupMap i) (u.center i) ^ 1 :=
      comap_le_exceptionalIdeal_pow (u.blowupMap i) (le_pow_one_of_le hb)
    rw [pow_one] at hI
    have hc : chainIdeal u hN (i + 1) =
        @idealSheafQuotient (u.obj (i + 1)) (hN (i + 1) hi')
          ((chainIdeal u hN i).comap (u.blowupMap i))
          (exceptionalIdeal (u.blowupMap i) (u.center i)) := by
      rw [chainIdeal_succ, dif_pos hi']
    rw [hc]
    exact (hcart i hi).mul_idealSheafQuotient hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → chainIdeal u hN i ≤ contactAt u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := sm 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show chainIdeal u hN 0 ≤ maxContactIdeal k (u.structMap 0 ≫ q) (u.ideal 0) μ
      have e1 : maxContactIdeal k (u.structMap 0 ≫ q) (u.ideal 0) μ =
          maxContactIdeal k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        maxContactIdeal_congr _ _ (by rw [BlowupSeq.structMap_zero]) _ _ u.ideal_zero μ
      have e2 : maxContactIdeal k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (maxContactIdeal k q A' μ).comap u.isoZero.hom := by
        simp only [maxContactIdeal_eq]
        exact derivIdealSheafIter_comap k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have ihj := ih hj.le
      have hb := hcen' j hj ihj
      have hw : chainIdeal u hN (j + 1) = u.weakTransformOne hN j hj (chainIdeal u hN j) hb :=
        MarkedBlowupSeq.weakTransformOne_unique u hN j hj (chainIdeal u hN j) hb
          (chainIdeal u hN (j + 1)) (heq' j hj hb)
      have := sm j hj.le
      have := sm (j + 1) hj1
      rw [hw]
      exact MarkedBlowupSeq.weakTransformOne_le_maxContactIdeal h u hμ hN j hj
        (chainIdeal u hN j) hb ihj
  exact ⟨chainIdeal u hN, rfl, fun i hi => heq' i hi (hcen' i hi (main i hi.le)),
    fun i hi => hcen' i hi (main i hi.le)⟩

end Hironaka

end
