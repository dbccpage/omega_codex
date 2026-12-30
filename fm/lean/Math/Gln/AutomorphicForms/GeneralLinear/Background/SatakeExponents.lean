import Gln.AutomorphicForms.GeneralLinear.Background.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

variable {k : Type} [Field k] [NumberField k]

def ht (v : Pl k) (z : ℂ) : ℝ := Real.log ‖z‖ / Real.log (q v)

end GeneralLinearForms.SatakeSystemBackground
