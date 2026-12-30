import Gln.AutomorphicForms.GeneralLinear.LabelledPrincipalSeries.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def IsUniformiserAndLevel {k : Type} [Field k] [NumberField k] (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (t : v.adicCompletion k) : Prop := Unif v ϖ ∧ t ≠ 0 ∧ ‖t‖ < 1

def WeakProductMembersLabelled : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t (c d : Form k) (W : RealIsobaricSum k) (L L' : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → IsWeakProduct c d W → HasFullPrincipalSeriesRelations c L → HasFullPrincipalSeriesRelations d L' →
  ∃ γ : Fin W.r → List (CharactersOfLevelTrivialAt v ϖ t × ℂ), (∀ i, HasFullPrincipalSeriesRelations (W.f i) (γ i)) ∧
    ∑ i, ((γ i : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).map fun x => (x.1, x.2 * ((q v ^ (-W.x i) : ℝ) : ℂ))) = (L : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).bind fun x => (L' : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).map fun y => x * y
def PrincipalSeriesListUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t (f g : Form k) (L L' : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations f L → HasFullPrincipalSeriesRelations g L' → Same f g → (L : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)) = L'
def PrincipalSeriesListConj : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t (f g : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations f L →
  (∀ᶠ u in cofinite, ∃ a, Sat u f.φ a ∧ Sat u g.φ (a.map fun z => conj z)) → HasFullPrincipalSeriesRelations g (L.map fun x => (x.1⁻¹, conj x.2))
def PrincipalSeriesListUnitarySymmetry : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) ϖ t (f : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)), IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations f L →
  (L : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).map (fun x => (x.1, (conj x.2)⁻¹)) = L

end GeneralLinearForms.LabelledPrincipalSeries
