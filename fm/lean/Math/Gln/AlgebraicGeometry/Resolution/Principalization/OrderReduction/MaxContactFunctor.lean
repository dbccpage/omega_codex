import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Hironaka

namespace MaxContactFunctor

@[reducible] def lowerFamily (A : ℕ → Principalization.{u}) (T : MarkedTriple.{u}) :
    ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq :=
  fun S _ j => A j S

noncomputable def mainFunctor (hinv : IsoInvariance.{u}) (A : ℕ → Principalization.{u}) :
    Principalization.{u} :=
  fun T => MaxContactBody.body hinv T (lowerFamily A T)

@[simp] theorem mainFunctor_apply (hinv : IsoInvariance.{u}) (A : ℕ → Principalization.{u})
    (T : MarkedTriple.{u}) :
    mainFunctor hinv A T = MaxContactBody.body hinv T (lowerFamily A T) := rfl

structure Hyp (P : ℕ → Prop) (T : MarkedTriple.{u}) : Prop where
  dim_prop : P T.dim
  orderLE : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)
  coSupport_nonempty : (coSupport T.ideal T.mult).Nonempty
  valid : T.Valid

theorem Hyp.coSupport_ne_empty {P : ℕ → Prop} {T : MarkedTriple.{u}} (h : Hyp P T) :
    coSupport T.ideal T.mult ≠ ∅ :=
  h.coSupport_nonempty.ne_empty

def IsOpenImmersionAtSource {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev starSeq (hinv : IsoInvariance.{u}) (A : ℕ → Principalization.{u})
    (T : MarkedTriple.{u}) (hv : T.Valid) :
    MarkedBlowupData (MaxContactStep.coverTriple T hv).structMap
      (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.coverTriple T hv).mult
      (MaxContactStep.coverTriple T hv).boundary :=
  MaxContactStep.coverSeq T hv hinv (lowerFamily A T)

structure StarFacts (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) : Prop where
  center_ne_top : ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
    ∀ i < (starSeq hinv A T h.valid).length,
      (starSeq hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : MarkedTriple.{u}) (h : Hyp P T), T.mult = 1 →
    ∀ i < (starSeq hinv A T h.valid).length,
      OrderCert ((starSeq hinv A T h.valid).toMarkedSeq.obj i)
        ((starSeq hinv A T h.valid).toMarkedSeq.structMap i ≫
          (MaxContactStep.coverTriple T h.valid).structMap)
        ((starSeq hinv A T h.valid).toMarkedSeq.ideal i) 1
        ((starSeq hinv A T h.valid).toMarkedSeq.boundaryLocus i)
        ((starSeq hinv A T h.valid).toMarkedSeq.center i)
  descends : ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
    ∃ d : BlowupData T.scheme,
      IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (starSeq hinv A T h.valid).toBlowupData.toSeq d.toSeq
  hypersurface : ∀ (T : MarkedTriple.{u}) (h : Hyp P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
      IsSmoothDivisor T.structMap (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).Valid →
      T.ideal = imageIdeal e J →
      IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (starSeq hinv A T h.valid).toBlowupData.toSeq
        (A 0 (T.withBoundary [Scheme.Hom.ker e])).toBlowupSeq
  resolves : ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
    coSupport ((starSeq hinv A T h.valid).ideal (starSeq hinv A T h.valid).length)
      (MaxContactStep.tuneMult T) = ∅

structure DescentFacts (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u}) : Prop where
  tuning : IsMarkedTunedIffStatement.{u}
  orderReductionField2 : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      IsOpenImmersionAtSource g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      OrderCert W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      OrderCert W p N μ Mem Z
  base_change : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChange L f).withBoundary E').scheme,
        orderAt ((T.baseChange L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (mainFunctor hinv A ((T.baseChange L f).withBoundary E')).toBlowupSeq
        (mainFunctor hinv A T).toBlowupSeq
  base_change_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange L f).scheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
      ((T.baseChange L f).withBoundary E').Valid →
      P ((T.baseChange L f).withBoundary E').dim →
      (∀ x : ↥((T.baseChange L f).withBoundary E').scheme,
        orderAt ((T.baseChange L f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
        (mainFunctor hinv A ((T.baseChange L f).withBoundary E')).toBlowupSeq
        (mainFunctor hinv A T).toBlowupSeq
  comp_openImmersion : ∀ (T : MarkedTriple.{u}) (h : Hyp P T) (d : BlowupData T.scheme)
      (D : StrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (starSeq hinv A T h.valid).toMarkedSeq.toBlowupSeq d.toSeq)
      (i : ℕ) (hi : i ≤ (starSeq hinv A T h.valid).length),
      IsOpenImmersionAtSource
        (D.comp i ((starSeq hinv A T h.valid).le_toBlowupSeq_length hi))
  locallyNoetherian : ∀ (T : MarkedTriple.{u}) (h : Hyp P T) (d : BlowupData T.scheme),
      IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (starSeq hinv A T h.valid).toBlowupData.toSeq d.toSeq →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (starSeq hinv A T h.valid).length,
        IsLocallyNoetherian ((starSeq hinv A T h.valid).obj i))
  isMarked : ∀ (T : MarkedTriple.{u}) (h : Hyp P T) (d : BlowupData T.scheme),
      IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
        (starSeq hinv A T h.valid).toBlowupData.toSeq d.toSeq →
      d.IsMarked T.structMap (MaxContactStep.tunedIdeal T h.valid)
        (MaxContactStep.tuneMult T) T.boundary
  isMarked_of_trim : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (d : BlowupData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.IsMarked T.structMap I m (MaxContactBody.trim T).boundary →
      d.IsMarked T.structMap I m T.boundary
  order_le : ∀ T : MarkedTriple.{u}, T.Valid →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.Seq) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toBlowupSeq.obj i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  smooth_pullback : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').Valid →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsPullbackSeq g
        (mainFunctor hinv A ((T.pullbackAlong Y q g).withBoundary E')).toBlowupSeq
        (mainFunctor hinv A T).toBlowupSeq
  smooth_pullback_strict : ∀ T : MarkedTriple.{u}, T.Valid → P T.dim →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.structMap = q →
    ∀ E' : List Y.IdealSheafData,
      MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q g).boundary E' →
      ((T.pullbackAlong Y q g).withBoundary E').Valid →
      P ((T.pullbackAlong Y q g).withBoundary E').dim →
      (∀ x : ↥((T.pullbackAlong Y q g).withBoundary E').scheme,
        orderAt ((T.pullbackAlong Y q g).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) →
      IsStrictPullbackSeq g
        (mainFunctor hinv A ((T.pullbackAlong Y q g).withBoundary E')).toBlowupSeq
        (mainFunctor hinv A T).toBlowupSeq
  flat_coverMap : ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
      AlgebraicGeometry.Flat (MaxContactStep.coverMap T h.valid)
  surjective_coverMap : ∀ (T : MarkedTriple.{u}) (h : Hyp P T),
      AlgebraicGeometry.Surjective (MaxContactStep.coverMap T h.valid)
  valid_subst_ker : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).Valid →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdeal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).Valid ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structMap) (imageIdeal ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  tunedIdeal_of_mult_one : ∀ (T : MarkedTriple.{u}) (hv : T.Valid), T.mult = 1 →
      MaxContactStep.tunedIdeal T hv = T.ideal
  valid_trim : ∀ T : MarkedTriple.{u}, T.Valid → (MaxContactBody.trim T).Valid
  valid_withDivisor : ∀ T : MarkedTriple.{u}, T.Valid → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structMap = q →
      IsSmoothDivisor T.structMap (Scheme.Hom.ker e) →
      (T.withBoundary [Scheme.Hom.ker e]).Valid

end MaxContactFunctor

end Hironaka
