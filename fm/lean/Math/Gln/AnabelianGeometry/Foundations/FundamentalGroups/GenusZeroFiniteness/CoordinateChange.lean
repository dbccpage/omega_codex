import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Invariant

noncomputable section

namespace PadicSections
namespace G
namespace Fin0St

open B HR GenusZeroSpecialisation MoebiusChainField Fin0

variable {K : Type} [Field K]

def IsKummerCoverCusp (l k : ℕ) (p : Option (HE.Cl K)) : Prop :=
  p = none ∨ p = some 0 ∨ ∃ c : HE.Cl K, p = some c ∧ c ^ (l ^ k) = 1

def IsTripodCoordinateStep (l k : ℕ) (z la : TM K l) : Prop :=
  z ^ (l ^ k) = tM l (GenusZeroFrobeniusCriterion.a3 K) ∧ ∃ p0 p1 pi : Option (HE.Cl K), IsKummerCoverCusp l k p0 ∧ IsKummerCoverCusp l k p1 ∧
    IsKummerCoverCusp l k pi ∧ p0 ≠ p1 ∧ p0 ≠ pi ∧ p1 ≠ pi ∧ ∃ c : HE.Cl K, moebiusPoint p0 pi p1 = some c ∧
    (la : AlgebraicClosure (RatFunc (HE.Cl K))) =
      moebiusCoordinate p0 pi (z : AlgebraicClosure (RatFunc (HE.Cl K))) / algebraMap (HE.Cl K) _ c

def Stab {l : ℕ} (la : TM K l) : Subgroup (TripodPairGroup K l) where
  carrier := {e | e.1.2 la = la}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by
    show x.1.2 (y.1.2 la) = la
    rw [show y.1.2 la = la from hy]
    exact hx
  inv_mem' := fun {x} hx => by
    show x.1.2.symm la = la
    rw [RingEquiv.symm_apply_eq]
    exact hx.symm

def IoP {l : ℕ} (la : TM K l) (io : TM K l →+* TM K l) (rs : Stab la →* TripodPairGroup K l) : Prop :=
  (∀ c : HE.Cl K, io (cM l (GenusZeroFrobeniusCriterion.a3 K) c) = cM l (GenusZeroFrobeniusCriterion.a3 K) c) ∧ io (tM l (GenusZeroFrobeniusCriterion.a3 K)) = la ∧
  Continuous rs ∧ (∀ e : Stab la, Tpi K l (rs e) = Tpi K l e) ∧
  (∀ (e : Stab la) (x : TM K l), io ((rs e).1.2 x) = (e : TripodPairGroup K l).1.2 (io x)) ∧
  ∀ f ∈ (Tpi K l).ker, ∃ e : Stab la, Tpi K l e = 1 ∧ rs e = f

def stepRestrictedSection {l : ℕ} {la : TM K l} (rs : Stab la →* TripodPairGroup K l) {W W1 : Subgroup (HE.GK K)}
    (s : W →* TripodPairGroup K l) (hle : W1 ≤ W) (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la) :
    W1 →* TripodPairGroup K l :=
  rs.comp ((s.comp (Subgroup.inclusion hle)).codRestrict (Stab la) hf)

def restr {l : ℕ} {W1 G' : Subgroup (HE.GK K)} (t : W1 →* TripodPairGroup K l) (h : G' ≤ W1) : G' →* TripodPairGroup K l :=
  t.comp (Subgroup.inclusion h)

end Fin0St

open Fin0St Fin0 HR GenusZeroSpecialisation MoebiusChainField

def TripodTowerInChains : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K],
    ((MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K) : IntermediateField _ _) ≤ chF l (GenusZeroFrobeniusCriterion.a3 K))

def StepEmbeddingExists : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (z la : TM K l),
    IsTripodCoordinateStep l k z la → ∃ (io : TM K l →+* TM K l) (rs : Stab la →* TripodPairGroup K l), IoP la io rs

def StepResiduePoints : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (z la : TM K l)
    (io : TM K l →+* TM K l), IsTripodCoordinateStep l k z la →
    (∀ c : HE.Cl K, io (cM l (GenusZeroFrobeniusCriterion.a3 K) c) = cM l (GenusZeroFrobeniusCriterion.a3 K) c) → io (tM l (GenusZeroFrobeniusCriterion.a3 K)) = la →
    ∀ u : ValuationSubring (HE.Cl K), (l : ClosureResidueField u) ≠ 0 →
      (∀ V x, IsOverResiduePoint l u V x → ∃ y, IsOverResiduePoint l u (V.comap io) y) ∧
      ∀ V V' x x' y y', IsOverResiduePoint l u V x → IsOverResiduePoint l u V' x' → IsOverResiduePoint l u (V.comap io) y →
        IsOverResiduePoint l u (V'.comap io) y' → u.valuation (y - y') < 1 → u.valuation (x - x') < 1

def Fin0DnC : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 G' : Subgroup (HE.GK K)) (hle : W1 ≤ W) (hG : G' ≤ W1), IsOpen (W : Set (HE.GK K)) →
      IsOpen (G' : Set (HE.GK K)) →
    ∀ (s s' : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s → KeepsResiduePointAtDegreeOne l W S s → IsSectionInertiaCommuting l W S s' → KeepsResiduePointAtDegreeOne l W S s' →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la)
      (hf' : ∀ g : W1, s' (Subgroup.inclusion hle g) ∈ Stab la),
    IsConjugateSectionByKernel (restr (stepRestrictedSection rs s hle hf) hG) (restr (stepRestrictedSection rs s' hle hf') hG) → IsConjugateSectionByKernel s s'

def StepFiniteness : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 : Subgroup (HE.GK K)) (hle : W1 ≤ W), IsOpen (W : Set (HE.GK K)) →
    ∀ (s : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s →
    (∀ g : W, (g : HE.GK K) ∈ W1 ↔ (s g).1.2 la = la) →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la),
    IsSectionInertiaCommuting l W1 S (stepRestrictedSection rs s hle hf) ∧ IsOpen (W1 : Set (HE.GK K)) ∧ (ConvergentSectionsHaveConjugateTerms l W1 S (stepRestrictedSection rs s hle hf) → ConvergentSectionsHaveConjugateTerms l W S s)

def ChainInvariantMoebius : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ (z : AlgebraicClosure (RatFunc k)) (S : Set (Option k)),
    ChainInvariant.Inv l a z S → ∀ p0 p1 pi : Option k, p0 ∈ S → p1 ∈ S → pi ∈ S → p0 ≠ p1 → p0 ≠ pi →
    p1 ≠ pi → ∀ c : k, moebiusPoint p0 pi p1 = some c →
    ChainInvariant.Inv l a (moebiusCoordinate p0 pi z / algebraMap k _ c)
      ((fun s => Option.map (fun d => d / c) (moebiusPoint p0 pi s)) '' S)

def StepFinitenessOfDescent : Prop := StepResiduePoints → Fin0DnC → StepFiniteness

end G
end PadicSections
