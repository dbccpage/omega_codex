import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceSumOfSquares
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.LaplaceEigenvalues

theorem main : St_sq := by
  intro l h
  have hc : conj (l.map (· ^ 2)).sum = (l.map (· ^ 2)).sum := by
    rw [map_multiset_sum, Multiset.map_map]
    conv_rhs => rw [← h, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
    simp [map_pow]
  refine ⟨(l.map (· ^ 2)).sum.re, ?_, ?_⟩
  · exact (Complex.conj_eq_iff_real.1 hc).elim fun r hr => by rw [hr, ofReal_re]
  · have : (l.map (· ^ 2)).sum.re = (l.map fun z => (z ^ 2).re).sum := by
      have := map_multiset_sum Complex.reAddGroupHom (l.map (· ^ 2))
      rw [Multiset.map_map] at this; exact this
    rw [this, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun z _ => ?_
    simp only [Function.comp, sq, mul_re]
    nlinarith [mul_self_nonneg z.im]

end GeneralLinearForms.Proofs₂.LaplaceSumOfSquares
