import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def PrincipalSeriesOfTrivialCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (f : Form k) (α : List ℂ), IsUniformiserAndLevel v ϖ t → HasIwahoriExponents v f α → HasFullPrincipalSeriesRelations f (α.map fun z => ((1 : CharactersOfLevelTrivialAt v ϖ t), z))

end GeneralLinearForms.IwahoriForms
