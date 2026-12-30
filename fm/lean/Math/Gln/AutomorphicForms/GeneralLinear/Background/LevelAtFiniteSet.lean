import Gln.AutomorphicForms.GeneralLinear.Background.Statement

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.SatakeSystemBackground
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def Lvl (S : Finset (Pl F)) (ε : ℝ) (φ : G F n → ℂ) : Prop :=
  ∀ v ∈ S, ∀ x ∈ KO v n, (∀ a b, ‖(x.val - 1) a b‖ ≤ ε) → ∀ g, φ (g * finitePlaceEmbedding v x) = φ g
end

end GeneralLinearForms.SatakeSystemBackground
