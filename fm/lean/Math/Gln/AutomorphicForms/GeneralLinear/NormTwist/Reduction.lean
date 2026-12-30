import Gln.AutomorphicForms.GeneralLinear.NormTwist.Statement

namespace GeneralLinearForms.NormTwist

def NormTwistReduction : Prop := NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → GodementJacquet.DetTwistInfinitesimalCharacter → St_twInf

end GeneralLinearForms.NormTwist
