import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters

open NumberField RamanujanSelberg Filter Complex
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.EigenformOfParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem eig {f : Form k} {S : Finset (Pl k)} {a : Sys k} (h : Par f S a) : Eigen f := by
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  exact this.mono fun v hv => ⟨a v, h v hv⟩

end GeneralLinearForms.Proofs₂.EigenformOfParameters
