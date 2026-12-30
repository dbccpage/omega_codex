import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIso
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

structure GeomInputs : Prop where
  maxContactTransport : MaxContactTransport.{u}
  exceptional_components_not_subset : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
      CoordinatesDef1 T.structMap Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → orderAt J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      exceptionalIdeal π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', IsComponentOf C' (↑(exceptionalIdeal π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  orderAt_baseChange : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.baseChange L f).scheme),
      orderAt (I.comap (pullback.fst T.structMap (specMapField T.base L f))) y =
        orderAt I ((pullback.fst T.structMap (specMapField T.base L f)).base y)
  controlledTransform_orderAt_le : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
      CoordinatesDef1 T.structMap Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → orderAt J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      exceptionalIdeal π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (exceptionalIdeal π Z).support → orderAt J' x' ≤ (c : ℕ∞)
  splitting_baseChange : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.baseChange L f).Valid →
    ∀ M N : T.scheme.IdealSheafData,
      IsMonomialSplitting T.boundary T.ideal M N →
      IsMonomialSplitting (T.baseChange L f).boundary (T.baseChange L f).ideal
        (M.comap (pullback.fst T.structMap (specMapField T.base L f)))
        (N.comap (pullback.fst T.structMap (specMapField T.base L f)))
  splitting_smooth_pullback : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      (T.pullbackAlong Y q h).Valid →
    ∀ M N : T.scheme.IdealSheafData,
      IsMonomialSplitting T.boundary T.ideal M N →
      IsMonomialSplitting (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
        (M.comap h) (N.comap h)
  splitting_exists : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∃ M N : T.scheme.IdealSheafData, IsMonomialSplitting T.boundary T.ideal M N
  splitting_unique : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      IsMonomialSplitting T.boundary T.ideal M N →
      IsMonomialSplitting T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  strictTransform_components : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
      CoordinatesDef1 T.structMap Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowup π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', IsComponentOf C' (↑(strictTransform π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (exceptionalIdeal π Z).support ∧
        IsComponentOf C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  monomialInputs : MonomialGeomInputs.{u}

end Hironaka

end
