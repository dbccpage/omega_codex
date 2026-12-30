import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def GlobMinus : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (F E K : Fld) [FiniteDimensional ℚ K], F ≤ E → E ≤ K →
  (∀ g ∈ Gal F, ∀ h ∈ Gal E, g * h * g⁻¹ ∈ Gal E) →
  ∀ c₀ : AbsGaloisRat, RegularReciprocity.St.IsComplexConjugationElement c₀ → c₀ ∈ Gal F → c₀ ∉ Gal E → (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → c' * c₀ ∈ Gal K) →
  (∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K) → (∀ P : Ideal Zb, Over p P → Ine P ≤ Gal K) →
  ∀ T : Finset (Ideal Zb), (∀ P₀ ∈ T, P₀.IsMaximal ∧ (p : Zb) ∉ P₀ ∧ DecompositionGroupAt P₀ ⊓ Gal F ≤ Gal E ⊓ Gal (cyc p)) →
  ∃ χ : Rep p 1, IsRep K χ ∧ (∃ a : ℕ, ∀ g ∈ Gal K, χ g ^ p ^ a = 1) ∧
    (∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∀ g ∈ Gal K, χ (c' * g * c') = (χ g)⁻¹) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (∀ P₀ ∈ T, ¬ LieOverSamePlace F P P₀) → ∀ g ∈ Ine P ⊓ Gal K, χ g = 1) ∧
    ∀ P₀ ∈ T, ∀ x : WeilDeligneTheory.Pt, x.k = K → LieOverSamePlace F x.P P₀ →
      ∃ w : x.W, (WeilDeligneTheory.weilReciprocityMap x w : x.K) ^ p = 1 ∧ χ (w : AbsGaloisRat) ≠ 1
def LocNonInv : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Fld) (x : WeilDeligneTheory.Pt) (χ : Rep p 1), k ≤ x.k → IsRep x.k χ →
  (p : Zb) ∉ x.P → ∀ f : (DecompositionGroupAt x.P ⊓ Gal k : Subgroup AbsGaloisRat) →* Multiplicative (ZMod p),
  (∀ g, f g = 1 ↔ (g : AbsGaloisRat) ∈ Gal x.k) → (∃ g : (DecompositionGroupAt x.P ⊓ Gal k : Subgroup AbsGaloisRat), (g : AbsGaloisRat) ∈ Ine x.P ∧ f g ≠ 1) →
  (∃ w : x.W, (WeilDeligneTheory.weilReciprocityMap x w : x.K) ^ p = 1 ∧ χ (w : AbsGaloisRat) ≠ 1) →
  ∃ g ∈ DecompositionGroupAt x.P ⊓ Gal k, ∃ h ∈ DecompositionGroupAt x.P ⊓ Gal x.k, χ (g * h * g⁻¹) ≠ χ h
def X_chi : Prop := BaseFieldDataClaims → GlobMinus → LocNonInv → AnticyclotomicCharacterExists
end ArtinGalois.AutomorphyLiftingGlobalData
