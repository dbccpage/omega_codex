import Gln.AutomorphicForms.GeneralLinear.Background.CofiniteProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.LargePlaceSets

section
variable {F : Type} [Field F] [NumberField F]

def SameF (g h : Form F) : Prop := ∀ᶠ v in cofinite, ∃ r, Sat v g.φ r ∧ Sat v h.φ r

end

end GeneralLinearForms.LargePlaceSets
