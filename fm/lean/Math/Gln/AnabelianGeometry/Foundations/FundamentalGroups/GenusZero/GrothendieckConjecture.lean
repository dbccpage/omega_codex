import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

def ReductionsMatchAt {K : Type} [Field K] {n : ℕ} (u : ValuationSubring (HE.Cl K))
    (a a' : Fin n → Option (HE.Cl K)) : Prop :=
  ∀ i : Fin n, ∃ σ : ClosureResidueField u ≃+* ClosureResidueField u, abar u a' i = Option.map σ (abar u a i)

def ReductionsMatchAtGoodPlaces : Prop :=
  ExistsSpecialisationIsomorphism →
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K]
    (a a' : Fin n → Option (HE.Cl K)), PtNorm a → PtNorm a' → GenusZeroSpecialisation.Fixed a → GenusZeroSpecialisation.Fixed a' →
    ∀ Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a', Continuous Ps → Continuous Ps.symm →
    (∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) →
    (∀ (i : Fin n) (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)),
      GenusZeroSpecialisation.Over l a (a i) W →
      ∃ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a'))
        (f : TowerAutPairGroup l a'), GenusZeroSpecialisation.Over l a' (a' i) W' ∧ towerPairProj l a' f = 1 ∧
        Ps '' GenusZeroSpecialisation.ExtensionInertiaGroup l a W = (fun x => f * x * f⁻¹) '' GenusZeroSpecialisation.ExtensionInertiaGroup l a' W') →
    ∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → Good p l u a' → ReductionsMatchAt u a a'

def TuplesEqOfReductionsMatch : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K]
    (a a' : Fin n → Option (HE.Cl K)), PtNorm a → PtNorm a' → GenusZeroSpecialisation.Fixed a → GenusZeroSpecialisation.Fixed a' →
    (∀ (p : ℕ) (u : ValuationSubring (HE.Cl K)), Good p l u a → Good p l u a' → ReductionsMatchAt u a a') →
    a = a'

def GaloisFixedIsRational : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : HE.Cl K),
    (∀ g : HE.GK K, g x = x) → ∃ c : K, algebraMap K (HE.Cl K) c = x

def ExistsPlaceResiduesFixed : Prop :=
  ∀ (l : ℕ) (K : Type) [Field K] [NumberField K] (T U : Finset K), (∀ c ∈ U, c ≠ 0) →
    ∃ (p : ℕ) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ ∧ p.Prime ∧ p ≠ l ∧ CharP (ClosureResidueField u) p ∧
      (∀ x : ClosureResidueField u, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
      (∀ c ∈ T, algebraMap K (HE.Cl K) c ∈ u) ∧
      (∀ c ∈ U, algebraMap K (HE.Cl K) c ∈ u ∧ (algebraMap K (HE.Cl K) c)⁻¹ ∈ u) ∧
      ∀ (c : K) (h : algebraMap K (HE.Cl K) c ∈ u) (σ : ClosureResidueField u ≃+* ClosureResidueField u),
        σ (res u _ h) = res u _ h

theorem genusZeroProLWeakGrothendieckConjecture_of (hS : ExistsSpecialisationIsomorphism) (hL : ReductionsMatchAtGoodPlaces) (hA : TuplesEqOfReductionsMatch) : GenusZeroProLWeakGrothendieckConjecture := by
  intro l n hl hn K _ _ a a' ha ha' hf hf' Ps hc hc' hpi hI
  exact hA l n hl K a a' ha ha' hf hf'
    (hL hS l n hl hn K a a' ha ha' hf hf' Ps hc hc' hpi hI)

end G
end PadicSections
