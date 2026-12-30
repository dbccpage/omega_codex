import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.TripodExampleStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]

def ContainsPlacesOverPrime (l : ℕ) (S : Set (ValuationSubring K)) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → (l : ClosureResidueField u) = 0 → HE.below u ∈ S

abbrev TM (K : Type) [Field K] (l : ℕ) := MarkedLineTower l (GenusZeroFrobeniusCriterion.a3 K)

abbrev TripodPairGroup (K : Type) [Field K] (l : ℕ) := TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)

abbrev Tpi (K : Type) [Field K] (l : ℕ) : TripodPairGroup K l →* HE.GK K := towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)

def IsGaussExtensionOver (l : ℕ) (u : ValuationSubring (HE.Cl K)) (w : ValuationSubring (TM K l)) : Prop :=
  (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ w ↔ c ∈ u) ∧ tM l (GenusZeroFrobeniusCriterion.a3 K) ∈ w ∧
  ∀ c ∈ u, w.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - cM l (GenusZeroFrobeniusCriterion.a3 K) c) = 1

def IsOverResiduePoint (l : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l)) (x : HE.Cl K) :
    Prop :=
  (∃ w, IsGaussExtensionOver l u w ∧ V ≤ w) ∧ (∀ c ∈ u, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V) ∧ u.valuation x = 1 ∧
  u.valuation (1 - x) = 1 ∧ V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - cM l (GenusZeroFrobeniusCriterion.a3 K) x) < 1

def PreservesValuationSubring {l : ℕ} (e : TripodPairGroup K l) (V : ValuationSubring (TM K l)) : Prop :=
  ∀ y, e.1.2 y ∈ V ↔ y ∈ V

def IsSectionInertiaCommuting (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  Continuous s ∧ (∀ g, Tpi K l (s g) = g) ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i : W, HE.InertAt (i : HE.GK K) u →
    ∀ f ∈ (Tpi K l).ker, s i * f = f * s i

def KeepsResiduePointAtDegreeOne (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl K)), p.Prime → u ≠ ⊤ → HE.below u ∉ S →
    HE.Fr p (g : HE.GK K) u 1 → ∃ V x, IsOverResiduePoint l u V x ∧ PreservesValuationSubring (s g) V

def IsConjugateSectionByKernel {l : ℕ} {W : Subgroup (HE.GK K)} (s s' : W →* TripodPairGroup K l) : Prop :=
  ∃ f ∈ (Tpi K l).ker, ∀ g, s' g = f * s g * f⁻¹

def SectionsTendstoUniformly {l : ℕ} {W : Subgroup (HE.GK K)} (ss : ℕ → (W →* TripodPairGroup K l)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ U : Subgroup (TripodPairGroup K l), U.Normal → IsOpen (U : Set (TripodPairGroup K l)) →
    ∃ i0, ∀ i, i0 ≤ i → ∀ g, ss i g * (s g)⁻¹ ∈ U

def ConvergentSectionsHaveConjugateTerms (l : ℕ) (W : Subgroup (HE.GK K)) (S : Set (ValuationSubring K)) (s : W →* TripodPairGroup K l) : Prop :=
  ∀ ss : ℕ → (W →* TripodPairGroup K l), (∀ i, IsSectionInertiaCommuting l W S (ss i)) → (∀ i, KeepsResiduePointAtDegreeOne l W S (ss i)) → SectionsTendstoUniformly ss s →
    ∃ i j, i ≠ j ∧ IsConjugateSectionByKernel (ss i) (ss j)

end Fin0

def GaloisSectionsHaveConjugateTerms : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ ss : ℕ → ((⊤ : Subgroup (HE.GK K)) →* Fin0.TripodPairGroup K l), (∀ i, Fin0.IsSectionInertiaCommuting l ⊤ S (ss i)) →
    (∀ i, Fin0.KeepsResiduePointAtDegreeOne l ⊤ S (ss i)) → ∃ i j, i ≠ j ∧ Fin0.IsConjugateSectionByKernel (ss i) (ss j)

end G
end PadicSections
