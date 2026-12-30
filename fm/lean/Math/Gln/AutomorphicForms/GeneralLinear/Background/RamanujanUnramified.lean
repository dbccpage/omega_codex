import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

variable (F : Type) [Field F] [NumberField F]
variable {F} in
def Ram (f : Form F) : Prop := ∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1

end GeneralLinearForms.SatakeSystemBackground
