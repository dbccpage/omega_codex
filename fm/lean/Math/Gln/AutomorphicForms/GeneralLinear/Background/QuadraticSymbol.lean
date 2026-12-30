import Gln.AutomorphicForms.GeneralLinear.Background.RamanujanUnramified

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
variable {k : Type} [Field k] [NumberField k]

def quadraticSymbolNat (m : ℕ) (v : Pl k) : ℂ := if (m : 𝓞 k) ∈ v.asIdeal then 0 else if ∃ x : 𝓞 k, x ^ 2 - m ∈ v.asIdeal then 1 else -1

end GeneralLinearForms.SatakeSystemBackground
