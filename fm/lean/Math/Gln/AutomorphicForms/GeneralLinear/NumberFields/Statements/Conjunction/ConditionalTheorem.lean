import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.ExtendedFrame
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.Towers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.UnitaryGroupLifts
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.Lifts

namespace GeneralLinearForms.Link

theorem rationalFieldConclusions_of_gaussian_and_rational (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : RationalFieldConclusions :=
  fun hI Q F hK hC hB hR => (nonempty_frame hK hR ((H hI).2 Q F hK hC hB)).elim LanglandsGroupStatements.rationalFieldConclusion_holds

theorem joinTower_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinTower :=
  fun hI Q F hK hC hB hR =>
    haveI : AutomorphicGLn.Statement.IsImaginaryQuadratic LanglandsGroupStatements.GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
    (nonempty_frame2 hK hR hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F LanglandsGroupStatements.GaussianRationalField) (hK.2 _).1)).elim LanglandsGroupStatements.endTower

theorem joinLift_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinLift :=
  fun hI Q F hK hC hB hR =>
    haveI : AutomorphicGLn.Statement.IsImaginaryQuadratic LanglandsGroupStatements.GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
    (nonempty_frame3 hK hR hB ((H hI).2 Q F hK hC hB) ((H hI).1 _ (F LanglandsGroupStatements.GaussianRationalField) (hK.2 _).1)).elim fun X =>
      ⟨LanglandsGroupStatements.endLift.1 X.toFrame, LanglandsGroupStatements.endLift.2 X⟩

end GeneralLinearForms.Link
