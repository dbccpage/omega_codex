import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.SectionStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CosetActionStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation MoebiusChainField SpecialisationDatum NrLE Fin0St Fin0

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

namespace Fin0

variable {K : Type} [Field K]

def IsAtCusp (l : ℕ) (i : Fin 3) (V : ValuationSubring (TM K l)) : Prop :=
  ![V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K)) < 1, V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - 1) < 1, tM l (GenusZeroFrobeniusCriterion.a3 K) ∉ V] i

def CuP (l : ℕ) (i : Fin 3) (V : ValuationSubring (TM K l)) : Prop :=
  (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V) ∧ IsAtCusp l i V

def TwoTermsConjugate (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ ss : ℕ → (W →* TripodPairGroup K l), (∀ i, IsSectionInertiaCommuting l W S (ss i)) → (∀ i, Pt1Q l W S (ss i)) → SectionsTendstoUniformly ss s →
    ∃ i j, i ≠ j ∧ IsConjugateSectionByKernel (ss i) (ss j)

def CuspidalOrTwoConjugate (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ ss : ℕ → (W →* TripodPairGroup K l), (∀ i, IsSectionInertiaCommuting l W S (ss i)) → (∀ i, Pt1Q l W S (ss i)) → SectionsTendstoUniformly ss s →
    (∃ i, IsCuspidalSection l (ss i)) ∨ ∃ i j, i ≠ j ∧ IsConjugateSectionByKernel (ss i) (ss j)

end Fin0

def CuspPlaceStabilisers : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (i : Fin 3),
    (∃ V : ValuationSubring (TM K l), CuP l i V) ∧
    ∀ V : ValuationSubring (TM K l), CuP l i V →
      IsClosed {e : TripodPairGroup K l | PreservesValuationSubring e V} ∧
      (∀ e : TripodPairGroup K l, ∃ f ∈ (Tpi K l).ker, PreservesValuationSubring (f⁻¹ * e) V) ∧
      (∀ f ∈ (Tpi K l).ker, CuP l i (V.comap (f : TripodPairGroup K l).1.2.toRingHom)) ∧
      (∀ z : (Tpi K l).ker, PreservesValuationSubring (z : TripodPairGroup K l) V → z ∈ ClosedLowerCentralTerm (Tpi K l).ker 2 → z = 1) ∧
      (∀ (y : (Tpi K l).ker) (N : ℕ), N ≠ 0 →
        (∃ z : (Tpi K l).ker, PreservesValuationSubring (z : TripodPairGroup K l) V ∧ y ^ N * z⁻¹ ∈ ClosedLowerCentralTerm (Tpi K l).ker 2) →
        ∃ z : (Tpi K l).ker, PreservesValuationSubring (z : TripodPairGroup K l) V ∧ y * z⁻¹ ∈ ClosedLowerCentralTerm (Tpi K l).ker 2) ∧
      ∀ e : TripodPairGroup K l, (∀ z ∈ (Tpi K l).ker, PreservesValuationSubring z V ↔ PreservesValuationSubring (e * z * e⁻¹) V) → PreservesValuationSubring e V

def ReducedPlaceOverPointOrCusp : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
  ∀ V, PtQ l u V → (∃ x, IsOverResiduePoint l u V x) ∨ ∃ i, IsAtCusp l i V

def FrobeniusLiftConjIntoStabiliser : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
  ∀ (p : ℕ), p.Prime → ∀ e : TripodPairGroup K l, HE.Fr p (Tpi K l e) u 1 → ∀ (i : Fin 3) (V Wc : ValuationSubring (TM K l)),
    PtQ l u V → IsAtCusp l i V → PreservesValuationSubring e V → CuP l i Wc → ∃ f ∈ (Tpi K l).ker, PreservesValuationSubring (f⁻¹ * e * f) Wc

def CuspFrobeniusLiftClassesFinite : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
  ∀ (p : ℕ), p.Prime → ∀ g : HE.GK K, HE.Fr p g u 1 → ∀ (i : Fin 3) (Wc : ValuationSubring (TM K l)),
    CuP l i Wc → ∃ T : Set (TripodPairGroup K l), T.Finite ∧ ∀ e : TripodPairGroup K l, Tpi K l e = g → PreservesValuationSubring e Wc →
      ∃ e₀ ∈ T, ∃ f ∈ (Tpi K l).ker, e = f⁻¹ * e₀ * f

def ReducedPlaceLiftClassesFinite : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
  ∀ (p : ℕ), p.Prime → ∀ g : HE.GK K, HE.Fr p g u 1 →
    ∃ T : Set (TripodPairGroup K l), T.Finite ∧ ∀ e : TripodPairGroup K l, Tpi K l e = g → (∃ V, PtQ l u V ∧ PreservesValuationSubring e V) →
      ∃ e₀ ∈ T, ∃ f ∈ (Tpi K l).ker, e = f⁻¹ * e₀ * f

def ReducedPlacesRestrictStep : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (z la : TM K l)
    (io : TM K l →+* TM K l), IsTripodCoordinateStep l k z la →
    (∀ c : HE.Cl K, io (cM l (GenusZeroFrobeniusCriterion.a3 K) c) = cM l (GenusZeroFrobeniusCriterion.a3 K) c) → io (tM l (GenusZeroFrobeniusCriterion.a3 K)) = la →
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 → ∀ V, PtQ l u V → PtQ l u (V.comap io)

def StepDescentWithCusps : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 G' : Subgroup (HE.GK K)) (hle : W1 ≤ W) (hG : G' ≤ W1), IsOpen (W : Set (HE.GK K)) →
      IsOpen (G' : Set (HE.GK K)) →
    ∀ (s s' : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s → Pt1Q l W S s → IsSectionInertiaCommuting l W S s' → Pt1Q l W S s' →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la)
      (hf' : ∀ g : W1, s' (Subgroup.inclusion hle g) ∈ Stab la),
    IsConjugateSectionByKernel (restr (stepRestrictedSection rs s hle hf) hG) (restr (stepRestrictedSection rs s' hle hf') hG) → IsConjugateSectionByKernel s s' ∨ IsCuspidalSection l s ∨ IsCuspidalSection l s'

def StepFinitenessWithCusps : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 : Subgroup (HE.GK K)) (hle : W1 ≤ W), IsOpen (W : Set (HE.GK K)) →
    ∀ (s : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s →
    (∀ g : W, (g : HE.GK K) ∈ W1 ↔ (s g).1.2 la = la) →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la),
    TwoTermsConjugate l W1 S (stepRestrictedSection rs s hle hf) → CuspidalOrTwoConjugate l W S s

def BaseFinitenessWithCusps : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Fin0.IsSectionInertiaCommuting l W S s →
    B.PureGroupConclusion l (Fin0.Tpi K l).ker W (Fin0.AdS s) → Fin0.TwoTermsConjugate l W S s

end G
end PadicSections
