import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenformTwistExistence
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.IwahoriForms

theorem main : IwahoriForms.TwistIsCuspForm → IwahoriForms.HeckeCharacterAlmostUnramified → ExistsTwistOfEigenform := by
  intro htwF hchU k _ _ f θ hθ hE
  obtain ⟨h1, h2⟩ := htwF k f.n f.φ θ hθ
  refine ⟨⟨f.n, f.pos, _, h1 f.cusp⟩, ?_⟩
  filter_upwards [hE, (hchU k θ hθ).1] with u ha he
  obtain ⟨a, ha⟩ := ha
  obtain ⟨e, he, -⟩ := he
  exact ⟨a, e, ha, he, h2 u a e ha he⟩

end GeneralLinearForms.Proofs₂.EigenformTwistExistence
