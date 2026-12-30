import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

def IsMonomialNear {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure IsLocallyMonomialTriple (T : MarkedTriple.{u}) : Prop where
  valid : T.Valid
  monomialNear : ∀ x ∈ coSupport T.ideal T.mult, IsMonomialNear T.boundary T.ideal x

theorem IsLocallyMonomialTriple.of_isMonomialTriple {T : MarkedTriple.{u}}
    (h : IsMonomialTriple T) : IsLocallyMonomialTriple T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure IsMonomialSpecLocal (P : ℕ → Prop) (F : Principalization.{u}) : Prop where
  center_subset_boundaryLocus :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).obj i)) ⊆
          MarkedBlowupSeq.boundaryLocus (F T) i
  cert :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        PrincCert ((F T).obj i) (MarkedBlowupSeq.stageMap (F T) i) ((F T).ideal i) T.mult
          (MarkedBlowupSeq.boundaryLocus (F T) i) ((F T).center i)
  base_change :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange L f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChange L f).withBoundary E') →
            P ((T.baseChange L f).withBoundary E').dim →
              IsPullbackSeq
                (Limits.pullback.fst T.structMap (specMapField T.base L f))
                (F ((T.baseChange L f).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  base_change_strict :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.baseChange L f).scheme.IdealSheafData),
        MarkedTriple.BoundaryEquiv (T.baseChange L f).boundary E' →
          IsLocallyMonomialTriple ((T.baseChange L f).withBoundary E') →
            P ((T.baseChange L f).withBoundary E').dim →
              IsStrictPullbackSeq
                (Limits.pullback.fst T.structMap (specMapField T.base L f))
                (F ((T.baseChange L f).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  center_eq :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = centerIdeal ((F T).ideal i) T.mult ((F T).boundary i)
  minLevel_ne_zero :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, minLevel ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  key_le :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (key ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (key ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  monomial_near :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ coSupport ((F T).ideal i) T.mult,
        IsMonomialNear ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).obj i)).Nonempty
  resolves :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      MarkedBlowupSeq.Resolves (F T)
  smooth_pullback :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsPullbackSeq h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  smooth_pullback_strict :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structMap = q →
        ∀ (E' : List Y.IdealSheafData),
          MarkedTriple.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
            IsLocallyMonomialTriple ((T.pullbackAlong Y q h).withBoundary E') →
              P ((T.pullbackAlong Y q h).withBoundary E').dim →
                IsStrictPullbackSeq h
                  (F ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSeq (F T).toBlowupSeq
  trivial_of_coSupport_empty :
    ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T → P T.dim →
      coSupport T.ideal T.mult = ∅ → (F T).length = 0

def KeyUnderSmoothLocal : Prop :=
  ∀ (T : MarkedTriple.{u}), IsLocallyMonomialTriple T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      IsLocallyMonomialTriple (T.pullbackAlong Y q h) →
      ((minLevel (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (key T.ideal T.mult T.boundary).Le
            (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((key T.ideal T.mult T.boundary).rank =
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (key T.ideal T.mult T.boundary).value =
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (key T.ideal T.mult T.boundary).sortedPositions =
              (key (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedPositions) →
          centerIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (centerIdeal T.ideal T.mult T.boundary).comap h) ∧
        ((centerIdeal T.ideal T.mult T.boundary).comap h = ⊤ →
          (key T.ideal T.mult T.boundary).Lt
              (key (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minLevel (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

theorem keyUnderSmooth_of_local (H : KeyUnderSmoothLocal.{u}) : KeyUnderSmooth.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (IsLocallyMonomialTriple.of_isMonomialTriple hT) Y q h hq
    (IsLocallyMonomialTriple.of_isMonomialTriple hT')

end MonomialStep

end Hironaka

end
