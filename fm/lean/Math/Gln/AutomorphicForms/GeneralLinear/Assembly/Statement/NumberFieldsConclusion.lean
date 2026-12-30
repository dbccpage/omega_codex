import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields

namespace GeneralLinearForms.LanglandsGroupStatements

theorem number_fields_conclusion_of_steps : RationalFieldConclusion → Mns → Degs → AllFieldsUnramifiedCharacterRules → Was → InducedDirichletMeans → WaP → Avg → SystemClassClosureAndUniqueness → Rng → St_fg → St_eig → TowerFieldConclusionImplication →
    SeparatingFamilyImplication → SeparationAllFieldsImplication → UniquenessAllFieldsImplication → St_seq → St_rec → St_mem → St_rem → St_loc → St_rest → St_matchA → St_endAll → EndAll := by
  intro eQ mn dg cr wa im wp av uq rg fg eig endK fam sep uqA seq rc mem rem loc rest mt fin
  have f := fam fg
  have r := rc mn dg wa wp
  have m := mem mn
  exact fin eQ mn cr wa rg eig endK (mt mn dg cr wa wp av uq (uqA cr im wp (sep dg cr f)) r (rest mn dg cr wa (seq cr f) m (rem mn dg cr wa r m) (loc dg)))

end GeneralLinearForms.LanglandsGroupStatements
