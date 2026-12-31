import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.NormPowerHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

variable {k : Type} [Field k] [NumberField k]

theorem differentiable_normPower_of_pos (v : Pl k) (hq : 0 < q v) : Differentiable ℂ fun s : ℂ => qs v s := by
  unfold qs
  exact Differentiable.const_cpow differentiable_neg (Or.inl (by exact_mod_cast hq.ne'))

end GeneralLinearForms.Proofs₂.NormPowerHolomorphy
