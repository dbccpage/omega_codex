import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisTheory.OpenSubgroupFixedFields

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open IntermediateField

def FiniteConstantFieldStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K' : Type) [Field ka] [Finite ka] [CharP ka p] [Field K'] [Algebra ka K'],
    B.IsFunField ka K' → ∀ (N : ℕ) (y y' : Fin N → K') (T : Set (ValuationSubring K')), T.Finite →
    (∀ s : ValuationSubring K', s ≠ ⊤ → s ∉ T → ∃ (hy : ∀ i, y i ∈ s) (hy' : ∀ i, y' i ∈ s) (a : ℕ),
      (∀ i, IsLocalRing.residue s ⟨y' i, hy' i⟩ = IsLocalRing.residue s ⟨y i, hy i⟩ ^ (p ^ a)) ∨
      (∀ i, IsLocalRing.residue s ⟨y i, hy i⟩ = IsLocalRing.residue s ⟨y' i, hy' i⟩ ^ (p ^ a))) →
    ∃ e : ℕ, (∀ i, y' i = y i ^ (p ^ e)) ∨ (∀ i, y i = y' i ^ (p ^ e))

def FrobeniusExponentUniqueness : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K' : Type) [Field ka] [Finite ka] [CharP ka p] [Field K'] [Algebra ka K'],
    B.IsFunField ka K' → ∀ (N : ℕ) (y y' : Fin N → K') (i₀ : Fin N), ¬ IsAlgebraic ka (y i₀) →
    (∀ e e' : ℕ, (∀ i, y' i = y i ^ (p ^ e)) → (∀ i, y' i = y i ^ (p ^ e')) → e = e') ∧
    (∀ e e' : ℕ, (∀ i, y' i = y i ^ (p ^ e)) → (∀ i, y i = y' i ^ (p ^ e')) → e = 0 ∧ e' = 0)

variable {K : Type} [Field K]

def SeparableFixedFieldOfSubgroup (H : Subgroup (HE.GK K)) : IntermediateField K (HE.Cl K) :=
  fixedField H ⊓ separableClosure K (HE.Cl K)

def HyperbolicSectionFirstStatement : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
    FiniteDimensional K (SeparableFixedFieldOfSubgroup H) ∧ IsGalois K (SeparableFixedFieldOfSubgroup H) ∧ (SeparableFixedFieldOfSubgroup H).fixingSubgroup = H ∧
    ∃ ka' : Subfield (SeparableFixedFieldOfSubgroup H), Finite ka' ∧ B.IsFunField ka' (SeparableFixedFieldOfSubgroup H)

def GaloisInclusionOfSubgroup {H : Subgroup (HE.GK K)} (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K) (g : HE.GK (SeparableFixedFieldOfSubgroup H)) : HE.GK K :=
  ((j.symm.trans g).trans j).restrictScalars K

def transportClosureValuationSubring {H : Subgroup (HE.GK K)} (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K) (u : ValuationSubring (HE.Cl (SeparableFixedFieldOfSubgroup H))) :
    ValuationSubring (HE.Cl K) :=
  u.comap (j.symm : HE.Cl K →+* HE.Cl (SeparableFixedFieldOfSubgroup H))

def ClosureIdentificationOverFixedField : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), Nonempty (HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K)

def GaloisGroupFixedFieldEmbedding : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) →
    ∀ j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K,
    (∀ g₁ g₂, GaloisInclusionOfSubgroup j (g₁ * g₂) = GaloisInclusionOfSubgroup j g₁ * GaloisInclusionOfSubgroup j g₂) ∧ Topology.IsEmbedding (GaloisInclusionOfSubgroup j) ∧
      Set.range (GaloisInclusionOfSubgroup j) = H

def ValuationPullbackCompatibility : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (H : Subgroup (HE.GK K)) (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K),
    (∀ g u, transportClosureValuationSubring j (HE.act g u) = HE.act (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u)) ∧
    (∀ g u n, HE.Fr p g u n ↔ HE.Fr p (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u) n) ∧
    (∀ g u, HE.InertAt g u ↔ HE.InertAt (GaloisInclusionOfSubgroup j g) (transportClosureValuationSubring j u)) ∧
    (∀ x, x ∈ HE.kSet (K := SeparableFixedFieldOfSubgroup H) p ↔ j x ∈ HE.kSet (K := K) p) ∧
    (∀ u, HE.below (transportClosureValuationSubring j u) = (HE.below u).comap (algebraMap K (SeparableFixedFieldOfSubgroup H))) ∧
    (∀ u, u = ⊤ ↔ transportClosureValuationSubring j u = ⊤)

def FinitelyManyPlacesAbove : Prop :=
  ∀ (K : Type) [Field K] (H : Subgroup (HE.GK K)), FiniteDimensional K (SeparableFixedFieldOfSubgroup H) →
    ∀ v : ValuationSubring K, {v' : ValuationSubring (SeparableFixedFieldOfSubgroup H) | v'.comap (algebraMap K (SeparableFixedFieldOfSubgroup H)) = v}.Finite

def HyperbolicSectionThirdStatement : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
    ∃ S₁ : Set (ValuationSubring K), S₁.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ →
      HE.below u ∉ S₁ → (∀ g, HE.InertAt g u → g ∈ H) ∧
      ∀ (d f : ℕ) (g : HE.GK K), HE.DegIs p u d → HE.Fr p g u d → 1 ≤ f → g ^ f ∈ H →
        (∀ f', 1 ≤ f' → f' < f → g ^ f' ∉ H) →
        Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap (SeparableFixedFieldOfSubgroup H) (HE.Cl K)))) = p ^ (d * f)

def AuxiliaryStatementTwentyFour : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
    ∀ (j : HE.Cl (SeparableFixedFieldOfSubgroup H) ≃ₐ[SeparableFixedFieldOfSubgroup H] HE.Cl K) (PL : Set (ValuationSubring (HE.Cl K)))
      (S₁ : Set (ValuationSubring K)), S₁.Finite → HR.IsDensePlaceSet p PL →
    (∀ u ∈ PL, HE.below u ∉ S₁ → (∀ g, HE.InertAt g u → g ∈ H) ∧
      ∀ (d f : ℕ) (g : HE.GK K), HE.DegIs p u d → HE.Fr p g u d → 1 ≤ f → g ^ f ∈ H →
        (∀ f', 1 ≤ f' → f' < f → g ^ f' ∉ H) →
        Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap (SeparableFixedFieldOfSubgroup H) (HE.Cl K)))) = p ^ (d * f)) →
    HR.IsDensePlaceSet (K := SeparableFixedFieldOfSubgroup H) p {u' | transportClosureValuationSubring j u' ∈ PL ∧ HE.below (transportClosureValuationSubring j u') ∉ S₁}

section Reb

open B

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def ExistsMarkedCurveWithFrobenius (k : Type) [Field k] (F : Subgroup E) (n g l Q : ℕ) (c : Fin n → F) (P : E → Prop) : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra k L) (_ : Algebra L A)
    (S : Fin n → HPlace k L), HR.IsHyperbolicCurveData k L A g S ∧
  ∃ al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F, HR.IsInertiaMarking F c l S al ∧
  ∃ ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S),
    twFrob Q ph ∧ HR.KeepsS l S ph ∧ ∃ e : E, P e ∧ HR.MarkingIntertwinesConj F l S ph al e

end Reb

def ConstantFieldIsoInvariance : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'], Nonempty (k ≃+* k') →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (n g l Q : ℕ)
      (c : Fin n → F) (P : E → Prop), ExistsMarkedCurveWithFrobenius k F n g l Q c P → ExistsMarkedCurveWithFrobenius k' F n g l Q c P

end OpenSubgroupUniqueness
end G
end PadicSections
