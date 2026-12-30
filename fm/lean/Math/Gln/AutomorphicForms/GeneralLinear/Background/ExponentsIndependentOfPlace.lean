import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def SatakeExponentsPlaceIndependent : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)), ProductsExactOff S →
  ∀ (f : Form F) (a : Pl F → Multiset ℂ), Par f S a → ∀ v ∉ S, ∀ w ∉ S, (a v).map (ht v) = (a w).map (ht w)

end GeneralLinearForms.SatakeSystemBackground
