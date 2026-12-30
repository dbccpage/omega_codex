import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.PoleOrders.PoleCountAdditive

open NumberField RamanujanSelberg Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.PoleCountAdditivity (eig syP symmetric_realShift symmetric_bind)

variable {k : Type} [Field k] [NumberField k]

def IsobaricSumOfMultiset (m : Multiset (ℝ × Form k × Sys k)) : RealIsobaricSum k := ⟨m.toList.length, fun i => (m.toList.get i).2.1, fun i => -(m.toList.get i).1⟩

theorem sum_get {β : Type} [AddCommMonoid β] (m : Multiset (ℝ × Form k × Sys k)) (g : ℝ × Form k × Sys k → β) : ∑ i : Fin m.toList.length, g (m.toList.get i) = (m.map g).sum := by
  have h := Fin.sum_univ_fun_getElem m.toList g
  conv_rhs => rw [← Multiset.coe_toList m, Multiset.map_coe, Multiset.sum_coe]
  simpa using h

theorem realShift_zero (a : Multiset (ℤ × ℂ)) : shR a 0 = a := by simp [shR]

end GeneralLinearForms.Proofs₂.GammaFactorParameterSum
