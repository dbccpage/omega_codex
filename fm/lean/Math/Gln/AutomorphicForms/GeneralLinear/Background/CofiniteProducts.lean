import Gln.AutomorphicForms.GeneralLinear.Background.RamanujanUnramified

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def ProdCof (F : Type) [Field F] [NumberField F] : Prop := ∀ S : Finset (Pl F), ∃ S' ⊇ S, ProductsExactOff S'

end GeneralLinearForms.SatakeSystemBackground
