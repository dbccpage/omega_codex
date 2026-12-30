import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField
namespace SolubleTowers
def Inside (P : ∀ (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [Algebra F K] [Algebra K M], Prop) : Prop :=
  ∀ (F K M : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M],
    Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}) → P F K M
def ArtinInside : Prop := Inside fun _ K M _ _ _ _ _ _ _ => ∀ (N : ℕ) (ρ : Gal(M/K) →* GL (Fin N) ℂ), (ArtinSatoTate.rep ρ).IsIrreducible → ρ ≠ 1 →
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ
def DedekindInside : Prop := Inside fun _ K M _ _ _ _ _ _ _ => ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] [Algebra K' M]
  [IsScalarTower K K' M], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K' s = g s * dedekindZeta K s
end SolubleTowers
