import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
open NumberField
noncomputable section
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def InfinitesimalCharacterBaseChange : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ d _ _ _ C => d = 2 → IsTotallyComplex k' → ∀ (A : Isob k) (A' : Isob k'),
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → ∀ φ : k' →+* ℂ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ = BaseChangeAndInduction.isobaricInfinitesimalCharacter A (φ.comp (incl C.le))
end UnitaryWhittaker
