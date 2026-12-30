import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace Hironaka

def OrderUnderFieldEnlargement : Prop :=
  ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structMap (specMapField T.base L f)),
          IsPullback a b' b (pullback.fst T.structMap (specMapField T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), orderAt (A.comap a) y = orderAt A (a y)

instance instSurjectivePullbackFstSpecMapField (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (specMapField k L f)) :=
  inferInstance

private theorem isPullbackSeq_monomialPrincipalization_baseChange (hGeom : MonomialGeomInputs.{u})
    (hinv : IsoInvariance.{u})
    (hord : OrderUnderFieldEnlargement.{u}) (T : MarkedTriple.{u})
    (hT : MonomialStep.IsLocallyMonomialTriple T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.baseChange L f).scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E')
    (hT' : MonomialStep.IsLocallyMonomialTriple ((T.baseChange L f).withBoundary E')) :
    IsPullbackSeq (pullback.fst T.structMap (specMapField T.base L f))
      (monomialPrincipalization hinv ((T.baseChange L f).withBoundary E')).toBlowupSeq
      (monomialPrincipalization hinv T).toBlowupSeq := by
  have : AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f)) :=
    inferInstance
  have hord' : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedTriple.mk T.base T.instField B pB IB T.mult EB).Valid →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structMap (specMapField T.base L f)),
          IsPullback a b' b (pullback.fst T.structMap (specMapField T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z) :=
    hord T hT.valid L f
  exact monomialPrincipalization_isPullbackSeq_of_flat hGeom hinv T
    (pullback T.structMap (specMapField T.base L f)) L
    (pullback.snd T.structMap (specMapField T.base L f))
    (pullback.fst T.structMap (specMapField T.base L f)) E' hT hE.symm hT' hord'

theorem monomialSpecLocal_monomialPrincipalization
    (hGeom : MonomialGeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hord : OrderUnderFieldEnlargement.{u}) (P : ℕ → Prop) :
    MonomialStep.IsMonomialSpecLocal P (monomialPrincipalization hinv) := by
  have hloop := monomialLoopSpec_monomialPrincipalization hGeom hinv
  have hne : ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
      ∀ i : ℕ, i < (monomialPrincipalization hinv T).length →
        (monomialPrincipalization hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
      (monomialPrincipalization_center_nonempty hGeom hinv T hT i hi)
  refine
    { center_subset_boundaryLocus := fun T hT _ => hloop.center_subset_boundaryLocus T hT
      cert := fun T hT _ => hloop.cert T hT
      base_change := ?_
      base_change_strict := ?_
      center_eq := fun T hT _ => hloop.center_eq T hT
      minLevel_ne_zero := fun T hT _ => hloop.minLevel_ne_zero T hT
      key_le := fun T hT _ => hloop.key_le T hT
      monomial_near := fun T hT _ => hloop.monomial_near T hT
      center_nonempty := fun T hT _ => hloop.center_nonempty T hT
      resolves := fun T hT _ => hloop.resolves T hT
      smooth_pullback := ?_
      smooth_pullback_strict := ?_
      trivial_of_coSupport_empty := fun T hT _ => hloop.trivial_of_coSupport_empty T hT }
  · intro T hT _ L instL charZeroInstance f E' hE hT' _
    exact isPullbackSeq_monomialPrincipalization_baseChange hGeom hinv hord T hT L f E' hE hT'
  · intro T hT _ L instL charZeroInstance f E' hE hT' _
    exact (isPullbackSeq_monomialPrincipalization_baseChange hGeom hinv hord T hT L f E' hE
      hT').isStrictPullbackSeq_of_surjective (hne T hT)
  · intro T hT _ Y q h instSm hq E' hE hT' _
    exact monomialPrincipalization_isPullbackSeq_of_smooth hGeom hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h instSm instSurj hq E' hE hT' _
    exact (monomialPrincipalization_isPullbackSeq_of_smooth hGeom hinv T hT Y q h hq E' hE
      hT').isStrictPullbackSeq_of_surjective (hne T hT)

end Hironaka
