import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def CoprimeFactorizationEtaleLift : Prop := ∀ (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (P : A[X]) (Q1 Q2 : 𝔯.ResidueField[X]),
  P.Monic → Q1.Monic → Q2.Monic → IsCoprime Q1 Q2 → P.map (algebraMap A 𝔯.ResidueField) = Q1 * Q2 →
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* 𝔯.ResidueField),
    ρ.comp (algebraMap A A') = algebraMap A 𝔯.ResidueField ∧
    ∃ P1 P2 : A'[X], P1.Monic ∧ P2.Monic ∧ IsCoprime P1 P2 ∧ P.map (algebraMap A A') = P1 * P2 ∧
      P1.map ρ = Q1 ∧ P2.map ρ = Q2
def LocalMinimalModelOfComplex : Prop := ∀ (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (rk : ℕ → ℕ)
  (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A), (∀ i, d (i + 1) * d i = 0) → (∃ m, ∀ i, m < i → rk i = 0) →
  ∃ g : A, g ∉ 𝔯 ∧ ∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) (Localization.Away g))
    (f : ∀ i, Matrix (Fin (rk i)) (Fin (rD i)) (Localization.Away g)) (f' : ∀ i, Matrix (Fin (rD i)) (Fin (rk i)) (Localization.Away g)),
    (∀ i, dD (i + 1) * dD i = 0) ∧ (∀ i a b, dD i a b ∈ 𝔯.map (algebraMap A (Localization.Away g))) ∧
    (∀ i, (d i).map (algebraMap A (Localization.Away g)) * f i = f (i + 1) * dD i) ∧
    (∀ i, dD i * f' i = f' (i + 1) * (d i).map (algebraMap A (Localization.Away g))) ∧
    ChainHomotopic dD (fun i => f' i * f i) 1 ∧ ChainHomotopic (fun i => (d i).map (algebraMap A (Localization.Away g))) (fun i => f i * f' i) 1
def BoundedSeqSimpleRootLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : ℕ) (P : ℕ → (Ql p)[X]) (Q : (Ql p)[X]) (α : Ql p),
  (∀ n, (P n).Monic ∧ (P n).natDegree = e) → PolynomialTendsto P Q → Q.IsRoot α → ¬ (derivative Q).IsRoot α →
  ∃ β : ℕ → Ql p, (∀ᶠ n in NatHyperfilter₂, (P n).IsRoot (β n)) ∧ Tendsto β NatHyperfilter₂ (𝓝 α) ∧
    ∀ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E → α ∈ E → (∀ n i, (P n).coeff i ∈ E) →
      ∀ᶠ n in NatHyperfilter₂, β n ∈ E
def SimplePointLiftingOfLemmas : Prop := CoprimeFactorizationEtaleLift → LocalMinimalModelOfComplex → SimplePointLifting
def FiniteOrderStructureOfRootLift : Prop := BoundedSeqSimpleRootLift → OccurringPointsClosed → SimplePointLifting → FormsAreSimplePoints → FiniteOrderSimplePointStructure
end ArtinGalois.Fam
