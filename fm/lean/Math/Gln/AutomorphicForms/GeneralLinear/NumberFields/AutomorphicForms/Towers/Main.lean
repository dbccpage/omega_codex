import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.FormsWithParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.ClosedSubfamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.AdelicSubfamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.CuspidalFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.SatakeParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.EigenformParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.ConjugatesAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.SumsOfEigenforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.PlacesAndPrimes
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.GaussianFieldTowers

namespace GeneralLinearForms.Link

theorem R.real : R.Real := open R in glue sequenceTheoremsPassToClosedSubfamily_holds adelicHypothesesRestrictToSubfamily_holds s_cusp s_sat s_vec s_cl s_ind s_mem placeOverPrimeBelowAndNorm_holds

theorem join_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : TowerConclusionsOfRationalPremises :=
  fun hI Q F hK hC hB =>
    haveI : AutomorphicGLn.Statement.IsImaginaryQuadratic LanglandsGroupStatements.GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
    (R.nonempty_frame2 R.real hI hK hC hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F LanglandsGroupStatements.GaussianRationalField) (hK.2 _).1)).elim
      fun X => ⟨LanglandsGroupStatements.rationalFieldConclusion_holds X.toFrame, LanglandsGroupStatements.endTower X⟩

end GeneralLinearForms.Link
