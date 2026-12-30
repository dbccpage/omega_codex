import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsAdd

open NumberField RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def TransferInputs : Prop := LiftsAndProducts ∧ PrimeInduction ∧ PrimeBaseChange ∧ HalfIntegralExponents ∧ ExponentsAdd
abbrev Cls := ∀ (k : Type) [Field k] [NumberField k], Prop
def TotallyRealFields : Cls := fun k _ _ => IsTotallyReal k
def TotallyRealOrCM : Cls := fun k _ _ => IsTotallyReal k ∨ IsCMField k

end GeneralLinearForms.SatakeSystemBackground
