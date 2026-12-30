import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderBaseChangeStable
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

structure LevelSquare (T : MarkedTriple.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  baseScheme : Scheme.{u}
  topScheme : Scheme.{u}
  bottom : baseScheme ⟶ T.scheme
  structMap : baseScheme ⟶ Spec (CommRingCat.of T.base)
  ideal : baseScheme.IdealSheafData
  mult : ℕ
  boundary : List baseScheme.IdealSheafData
  left : topScheme ⟶ baseScheme
  top : topScheme ⟶ Y
  bottom_structMap : bottom ≫ T.structMap = structMap
  dim_le : schemeDim baseScheme ≤ T.dim
  isPullback : IsPullback left top bottom g
  valid : (MarkedTriple.mk T.base baseScheme structMap ideal mult boundary).Valid

namespace LevelSquare

variable {T : MarkedTriple.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev triple (S : LevelSquare T g) : MarkedTriple.{u} :=
  MarkedTriple.mk T.base S.baseScheme S.structMap S.ideal S.mult S.boundary

abbrev upTriple (S : LevelSquare T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.topScheme.IdealSheafData) :
    MarkedTriple.{u} :=
  (S.triple.pullbackGen S.topScheme k' (S.top ≫ q) S.left).withBoundary E

theorem orderAt_comap_left (S : LevelSquare T g) (hT : T.Valid)
    (hg : OrderBaseChangeStable T g) (A : S.baseScheme.IdealSheafData) (y : ↥S.topScheme) :
    orderAt (A.comap S.left) y = orderAt A (S.left.base y) := by
  have hval :
      (MarkedTriple.mk T.base S.baseScheme S.structMap S.ideal T.mult S.boundary).Valid :=
    { charZero := S.valid.charZero
      locallyOfFiniteType := S.valid.locallyOfFiniteType
      nonzeroOnComponents := S.valid.nonzeroOnComponents
      one_le_mult := hT.one_le_mult
      quasiCompact := S.valid.quasiCompact
      smooth := S.valid.smooth
      snc := S.valid.snc }
  exact hg S.baseScheme S.bottom S.structMap S.ideal S.boundary hval S.bottom_structMap
    S.topScheme S.left S.top S.isPullback A y

theorem orderAt_comap_left_bound (S : LevelSquare T g) (hT : T.Valid)
    (hg : OrderBaseChangeStable T g) (A : S.baseScheme.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.baseScheme, orderAt A x ≤ c) (y : ↥S.topScheme) :
    orderAt (A.comap S.left) y ≤ c := by
  rw [S.orderAt_comap_left hT hg A y]
  exact hA (S.left.base y)

theorem flat_left (S : LevelSquare T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end LevelSquare

def NonMonomialBaseChange (T : MarkedTriple.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : LevelSquare T g) (E : List S.topScheme.IdealSheafData),
    MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.upTriple k' q E).Valid →
      nonMonomialPart E (S.ideal.comap S.left)
        = (nonMonomialPart S.boundary S.ideal).comap S.left

def RuleBaseChange (F : Principalization.{u}) (n : ℕ) (T : MarkedTriple.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : LevelSquare T g),
    (∀ x : ↥S.baseScheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.topScheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.upTriple k' q E).Valid →
      schemeDim S.topScheme ≤ n →
        IsPullbackSeq S.left (F (S.upTriple k' q E)).toBlowupSeq (F S.triple).toBlowupSeq

def MonomialBodyBaseChange (τ : IsoInvariance.{u}) (T : MarkedTriple.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : LevelSquare T g),
    MonomialStep.IsLocallyMonomialTriple S.triple →
    ∀ (E : List S.topScheme.IdealSheafData),
      MarkedTriple.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
      MonomialStep.IsLocallyMonomialTriple (S.upTriple k' q E) →
        IsPullbackSeq S.left
          (monomialPrincipalization τ (S.upTriple k' q E)).toBlowupSeq
          (monomialPrincipalization τ S.triple).toBlowupSeq

structure BaseChangeHyp (τ : IsoInvariance.{u}) (F : Principalization.{u}) (n : ℕ)
    (T : MarkedTriple.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : RuleBaseChange F n T g k' q
  flat : AlgebraicGeometry.Flat g
  monomialBody : MonomialBodyBaseChange τ T g k' q
  nonMonomial : NonMonomialBaseChange T g k' q
  order : OrderBaseChangeStable T g

end Hironaka

end
