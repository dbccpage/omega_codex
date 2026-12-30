import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

namespace NumberField

class TrivialFieldCondition (k : Type) [Field k] [NumberField k] : Prop where
  h : True

instance (k : Type) [Field k] [NumberField k] : TrivialFieldCondition k := ⟨trivial⟩

end NumberField
