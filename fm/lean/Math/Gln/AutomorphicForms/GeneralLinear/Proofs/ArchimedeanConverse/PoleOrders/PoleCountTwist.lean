import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters

open NumberField RamanujanSelberg Filter Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.PoleCountTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem poleCount_add₂ (a b : Multiset (ℤ × ℂ)) (s : ℂ) : pc (a + b) s = pc a s + pc b s := by
  simp [pc, lR, Multiset.map_add, Multiset.filter_add]

end GeneralLinearForms.Proofs₂.PoleCountTwist
