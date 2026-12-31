import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

namespace GeneralLinearForms.SatakeUniqueness

def SatakeUniquenessImplication : Prop := NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → SatakeParametersUnique₂
def MemberSystemsClaim : Prop := IsobaricMembersHaveSystems

end GeneralLinearForms.SatakeUniqueness
