import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.CharacterAtPrimes

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGalois.BNodes14

def IsAlgebraicCharacterPrimeToP (E Mf : Fld) {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (w : (Qb →+* Ql p) → ℤ) (ν : Rep p 1) : Prop :=
  IsRep Mf ν ∧
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal Mf,
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ν g ^ n = 1) ∧
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal Mf, ν (c * g * c) = (ν g)⁻¹) ∧
  ∀ P, Over p P → ∀ j' : Qb →+* Ql p, Ind j' P → (∀ x ∈ E, j' x = j x) →
    ∃ F' : Fld, Mf ≤ F' ∧ FiniteDimensional ℚ F' ∧
      Nat.Coprime ((Ine P ⊓ Gal F').relIndex (Ine P ⊓ Gal Mf)) p ∧
      IsCrystallineRep (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j' ν) ∧
      ∀ γ : Γ p, HasHodgeTateWeightMultiset (localGaloisSubgroup j' Mf P) (pullbackToLocalGalois j' ν) γ {-(w ((γ : Ql p →+* Ql p).comp j'))}
def AlgEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Fld) (j : Qb →+* Ql p), 7 ≤ p →
  (∃ a : ℚ, a < 0 ∧ E = sqrtF a ∧ ¬ ∃ b : ℚ, b ^ 2 = a) → SplitIn E p →
  ∀ Mf : Fld, E ≤ Mf → FiniteDimensional ℚ Mf → IsCMSubfield Mf → UnrIn Mf p → ∀ w : (Qb →+* Ql p) → ℤ,
  (∀ σ σ' : Qb →+* Ql p, (∀ x ∈ Mf, σ x = σ' x) → w σ = w σ') → ∃ ν : Rep p 1, IsAlgebraicCharacterPrimeToP E Mf j w ν
def TwistHasProPImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (E Mf : Fld) (j : Qb →+* Ql p) (w : (Qb →+* Ql p) → ℤ)
  (ν : Rep p 1), FiniteDimensional ℚ Mf → IsAlgebraicCharacterPrimeToP E Mf j w ν → ∃ ψ : Rep p 1, IsCharacterWithWeights E Mf j w ψ
def CharacterExistsOfAlgebraic : Prop := AlgEx → TwistHasProPImage → ArtinGalois.BNodes12.CrystallineCharacterExistsGeSeven

end ArtinGalois.BNodes14
