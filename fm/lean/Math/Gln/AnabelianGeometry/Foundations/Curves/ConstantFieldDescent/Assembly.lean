import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderBasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Descent
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderBasis

namespace PadicSections.G.Assembly₄

open PadicSections.G.ConstantFieldDescentStatement

theorem constant_field_descent_of (_hBx : PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) (hKp : PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause) : GxD :=
  PadicSections.G.PoleOrderBasisStatement.constant_field_descent_of_poleOrderBasisDescent hKp PadicSections.G.PoleOrderBasis.str PadicSections.G.FieldDescent.dsc

end PadicSections.G.Assembly₄
