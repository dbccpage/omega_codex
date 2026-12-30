import Gln.Functoriality.Statements.Statements.AdmissibleFields.Statement
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
open NumberField SolubleTowers
namespace AdmissibleField
def CheckFields : Prop := (∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K ∨ IsCMField K → Admissible K) ∧
  (∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'],
    SolubleClosure K K' → Admissible K → Admissible K') ∧
  (∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K],
    SolubleClosure F K → Admissible K) ∧
  ∀ (K : Type) [Field K] [NumberField K], Admissible K ↔ SolubleClosure (maximalRealSubfield K) K
def CheckKernel : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ →
  (Admissible K ∧ Group.IsSolvable ρ.range) ∨ (IsTotallyReal K ∧
    ((∀ c (ι : AlgebraicClosure K →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (ρ c).val = a • 1) ∨ Group.IsSolvable
      ((Subgroup.normalClosure {c | ∃ φ : AlgebraicClosure K →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ))) → AdmKernel K N ρ
def SolubleConjugationFieldExamples : Prop :=
  (∀ (F M : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M],
    Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}) → Admissible M) ∧
  ∀ (F' K K' : Type) [Field F'] [NumberField F'] [IsTotallyReal F'] [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Algebra F' K'], Admissible K → Admissible (IntermediateField.adjoin K (Set.range (algebraMap F' K')))
end AdmissibleField
