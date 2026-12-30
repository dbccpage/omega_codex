import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
open NumberField RamanujanSelberg
noncomputable section
namespace SolubleTowers
def MixedTransfers : Prop := ∀ (F F' K K' : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field F'] [NumberField F'] [IsTotallyReal F']
  [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra F F'] [Algebra F K] [Algebra K K'] [Algebra F' K'] [Algebra F K']
  [IsScalarTower F K K'] [IsScalarTower F F' K'], SolubleClosure F K →
  SolubleClosure (IntermediateField.adjoin K (Set.range (algebraMap F' K'))) K' → C1 K K' ∧ BaseChangeExists K K'
def StrongInside : Prop := ∀ (F K M : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [IsGalois F M], SolubleClosure F K →
  Group.IsSolvable (Subgroup.normalClosure {c : Gal(M/F) | ∃ φ : M →+* ℂ, ComplexEmbedding.IsConj φ c}) →
  ArtinIf K fun _ ρ => ∃ ι : M →ₐ[K] AlgebraicClosure K, ∀ σ, (∀ x, σ (ι x) = ι x) → ρ σ = 1
end SolubleTowers
