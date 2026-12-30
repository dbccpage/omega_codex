import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.ConjugacyDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.LimitStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.KummerCoordinate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.ActionOnKernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.OuterRepresentationStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation MoebiusChainField SpecialisationDatum NrLE Fin0St Fin0

def TripodTowerInChainsAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
    ((MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K) : IntermediateField _ _) ≤ chF l (GenusZeroFrobeniusCriterion.a3 K))

def StepEmbeddingExistsAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (z la : TM K l),
    IsTripodCoordinateStep l k z la → ∃ (io : TM K l →+* TM K l) (rs : Stab la →* TripodPairGroup K l), IoP la io rs

def StepResiduePointsAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (z la : TM K l)
    (io : TM K l →+* TM K l), IsTripodCoordinateStep l k z la →
    (∀ c : HE.Cl K, io (cM l (GenusZeroFrobeniusCriterion.a3 K) c) = cM l (GenusZeroFrobeniusCriterion.a3 K) c) → io (tM l (GenusZeroFrobeniusCriterion.a3 K)) = la →
    ∀ u : ValuationSubring (HE.Cl K), (l : ClosureResidueField u) ≠ 0 →
      (∀ V x, IsOverResiduePoint l u V x → ∃ y, IsOverResiduePoint l u (V.comap io) y) ∧
      ∀ V V' x x' y y', IsOverResiduePoint l u V x → IsOverResiduePoint l u V' x' → IsOverResiduePoint l u (V.comap io) y →
        IsOverResiduePoint l u (V'.comap io) y' → u.valuation (y - y') < 1 → u.valuation (x - x') < 1

def StepDescentConclusionAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 G' : Subgroup (HE.GK K)) (hle : W1 ≤ W) (hG : G' ≤ W1), IsOpen (W : Set (HE.GK K)) →
      IsOpen (G' : Set (HE.GK K)) →
    ∀ (s s' : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s → KeepsResiduePointAtDegreeOne l W S s → IsSectionInertiaCommuting l W S s' → KeepsResiduePointAtDegreeOne l W S s' →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la)
      (hf' : ∀ g : W1, s' (Subgroup.inclusion hle g) ∈ Stab la),
    IsConjugateSectionByKernel (restr (stepRestrictedSection rs s hle hf) hG) (restr (stepRestrictedSection rs s' hle hf') hG) → IsConjugateSectionByKernel s s'

def StepFinitenessAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
    S.Finite → ContainsPlacesOverPrime l S → ∀ (k : ℕ) (z la : TM K l) (io : TM K l →+* TM K l)
    (rs : Stab la →* TripodPairGroup K l), IsTripodCoordinateStep l k z la → IoP la io rs →
    ∀ (W W1 : Subgroup (HE.GK K)) (hle : W1 ≤ W), IsOpen (W : Set (HE.GK K)) →
    ∀ (s : W →* TripodPairGroup K l), IsSectionInertiaCommuting l W S s →
    (∀ g : W, (g : HE.GK K) ∈ W1 ↔ (s g).1.2 la = la) →
    ∀ (hf : ∀ g : W1, s (Subgroup.inclusion hle g) ∈ Stab la),
    IsSectionInertiaCommuting l W1 S (stepRestrictedSection rs s hle hf) ∧ IsOpen (W1 : Set (HE.GK K)) ∧ (ConvergentSectionsHaveConjugateTerms l W1 S (stepRestrictedSection rs s hle hf) → ConvergentSectionsHaveConjugateTerms l W S s)

def TripodGeometricGroupAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
    IsTopologicalGroup (Fin0.TripodPairGroup K l) ∧
    CompactSpace (Fin0.Tpi K l).ker ∧ T2Space (Fin0.Tpi K l).ker ∧
    (∀ [IsTopologicalGroup (Fin0.TripodPairGroup K l)],
      Sep (Fin0.Tpi K l).ker ∧
      (∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker j, ∀ N : ℕ, N ≠ 0 →
        y ^ N ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker (j + 1) → y ∈ ClosedLowerCentralTerm (Fin0.Tpi K l).ker (j + 1))) ∧
    (∀ z : (Fin0.Tpi K l).ker, (∀ y : (Fin0.Tpi K l).ker, z * y = y * z) → z = 1) ∧
    Continuous (fun q : Fin0.TripodPairGroup K l × (Fin0.Tpi K l).ker => q.1 * (q.2 : Fin0.TripodPairGroup K l) * q.1⁻¹)

def CuspGeneratorsGenerateAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∃ x : Fin 2 → (Fin0.Tpi K l).ker, NrLE.Gen x ∧
    ∀ (p : ℕ), p.Prime → p ≠ l → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) →
    ∀ e : Fin0.TripodPairGroup K l, HE.Fr p (Fin0.Tpi K l e) u 1 →
      ∀ i, ∃ g ∈ (Fin0.Tpi K l).ker,
        e * ((x i : Fin0.TripodPairGroup K l)) * e⁻¹ = g * (x i : Fin0.TripodPairGroup K l) ^ p * g⁻¹

def FrobeniusLiftsSamePointAllPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime → p.Prime → p ≠ l →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) → Nonempty (Dat l (GenusZeroFrobeniusCriterion.a3 K) u) →
  ∀ (e e' : Fin0.TripodPairGroup K l), Fin0.Tpi K l e = Fin0.Tpi K l e' → HE.Fr p (Fin0.Tpi K l e) u 1 →
  ∀ (V V' : ValuationSubring (Fin0.TM K l)) (x x' : HE.Cl K),
    Fin0.IsOverResiduePoint l u V x → Fin0.IsOverResiduePoint l u V' x' → Fin0.PreservesValuationSubring e V → Fin0.PreservesValuationSubring e' V' →
    (u.valuation (x ^ p - x) < 1) ∧
    (u.valuation (x - x') < 1 → ∃ f ∈ (Fin0.Tpi K l).ker, e' = f⁻¹ * e * f)

def ResiduePointUniqueAllPrimes : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime → p.Prime → p ≠ l →
  ∀ (u : ValuationSubring (HE.Cl K)), Good p l u (GenusZeroFrobeniusCriterion.a3 K) → Nonempty (Dat l (GenusZeroFrobeniusCriterion.a3 K) u) →
  ∀ (e : Fin0.TripodPairGroup K l), HE.Fr p (Fin0.Tpi K l e) u 1 →
  ∀ (V V' : ValuationSubring (Fin0.TM K l)) (x x' : HE.Cl K),
    Fin0.IsOverResiduePoint l u V x → Fin0.IsOverResiduePoint l u V' x' → Fin0.PreservesValuationSubring e V → Fin0.PreservesValuationSubring e V' →
    u.valuation (x - x') < 1) ∧
  (∀ (K : Type) [Field K] [NumberField K] (l : ℕ) (u : ValuationSubring (HE.Cl K))
    (V : ValuationSubring (Fin0.TM K l)) (x : HE.Cl K) (f : Fin0.TripodPairGroup K l),
    f ∈ (Fin0.Tpi K l).ker → Fin0.IsOverResiduePoint l u V x → Fin0.IsOverResiduePoint l u (V.comap f.1.2.toRingHom) x)

def SectionLimitAllPrimes : Prop :=
  HermiteFrobeniusOpenSubgroup → CuspGeneratorsGenerateAllPrimes → TripodGeometricGroupAllPrimes →
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ ss : ℕ → (W →* Fin0.TripodPairGroup K l), (∀ i, Fin0.IsSectionInertiaCommuting l W S (ss i)) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : W →* Fin0.TripodPairGroup K l, Fin0.IsSectionInertiaCommuting l W S s ∧
    Fin0.SectionsTendstoUniformly (fun i => ss (φ i)) s

def SectionBaseFinitenessAllPrimes : Prop :=
  HermiteFrobeniusOpenSubgroup → FrobeniusLiftsSamePointAllPrimes → CuspGeneratorsGenerateAllPrimes → TripodGeometricGroupAllPrimes →
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Fin0.IsSectionInertiaCommuting l W S s →
    B.PureGroupConclusion l (Fin0.Tpi K l).ker W (Fin0.AdS s) → Fin0.ConvergentSectionsHaveConjugateTerms l W S s

def SectionHasStepAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Continuous s → (∀ g, Fin0.Tpi K l (s g) = g) →
    ∃ (k : ℕ) (z la : Fin0.TM K l), Fin0St.IsTripodCoordinateStep l k z la ∧ Fin0.ActsAsCuspGenerators ze s la

def SectionPureConclusionAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Continuous s → (∀ g, Fin0.Tpi K l (s g) = g) →
    Fin0.ActsAsCuspGenerators ze s (HR.tM l (GenusZeroFrobeniusCriterion.a3 K)) → B.PureGroupConclusion l (Fin0.Tpi K l).ker W (Fin0.AdS s)

def GenusZeroSectionInputAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ ss : ℕ → ((⊤ : Subgroup (HE.GK K)) →* Fin0.TripodPairGroup K l), (∀ i, Fin0.IsSectionInertiaCommuting l ⊤ S (ss i)) →
    (∀ i, Fin0.KeepsResiduePointAtDegreeOne l ⊤ S (ss i)) → ∃ i j, i ≠ j ∧ Fin0.IsConjugateSectionByKernel (ss i) (ss j)

def TripodSectionFinitenessAllPrimes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin 3 → π.ker), GenusZeroNumberField.Keeps π c → ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S → HR.InertiaInnerOutside π S →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ b : Fin 3 → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l (by decide) π c ze u b) →
  ∀ sec : ℕ → (HE.GK K →* E), (∀ i, Continuous (sec i)) → (∀ i g, π (sec i g) = g) →
    (∀ i, SecGH.UnrSec π S (sec i)) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → Fin0.PtAt l π c (sec i) u) →
  ∃ i j, i ≠ j ∧ Fin0.Cnj π (sec i) (sec j)

def GenusZeroFiniteOrientedAllPrimes : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (ze : ℕ → HE.Cl K), GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker),
    (∀ i, Continuous (π i)) → (∀ i, Function.Surjective (π i)) → (∀ i, GenusZeroNumberField.Keeps (π i) (c i)) →
    (∀ i, HR.InertiaInnerOutside (π i) S) →
    (∀ i, ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      ∃ b : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn (π i) (c i) ze u b) →
  ∃ i j, i ≠ j ∧ GenusZeroFrobeniusCriterion.Out hn (π i) (π j) (c i) (c j)

def StepFinitenessOfDescentAllPrimes : Prop := StepResiduePointsAllPrimes → StepDescentConclusionAllPrimes → StepFinitenessAllPrimes

def StepDescentAllPrimes : Prop :=
  StepResiduePointsAllPrimes → ResiduePointUniqueAllPrimes → FrobeniusLiftsSamePointAllPrimes → CuspGeneratorsGenerateAllPrimes → CocycleWeightSplitting → CocycleTrivial → GoodOfDegreeOneFrobenius →
    TripodGeometricGroupAllPrimes → StepDescentConclusionAllPrimes

def TripodSectionFinitenessReduction : Prop := GenusZeroSectionInputAllPrimes → TripodSectionFinitenessAllPrimes

end G
end PadicSections
