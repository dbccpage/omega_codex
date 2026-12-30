import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.AdjointIdempotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.InnerProductAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.Proofs₂.AdjointIdempotent

theorem main : ClassInnerProductProperties → ClassInnerProductAdjoint := by
  intro ipT k _ _ _ _ f φ ψ μ hφ hψ
  have I1 : ∀ y, Integrable (fun g => φ (g * y) * conj (ψ g)) (mu0 k f.n) := (ipT k f φ ψ hφ hψ).1
  have I2 : ∀ y, Integrable (fun g => φ g * conj (ψ (g * y))) (mu0 k f.n) := fun y => by
    have h2 := Complex.conjCLE.toContinuousLinearMap.integrable_comp ((ipT k f ψ φ hψ hφ).1 y)
    refine h2.congr (Filter.Eventually.of_forall fun g => ?_)
    simp [mul_comm]
  have L : ip (act μ φ) ψ = ∑ y ∈ μ.support, μ y * ip (fun g => φ (g * y)) ψ := by
    unfold ip
    rw [← Finset.sum_congr rfl fun y _ => integral_const_mul (μ y) _, ← integral_finset_sum _ fun y _ => (I1 y).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show act μ φ g * conj (ψ g) = _
    unfold act Finsupp.sum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have Rr : ip φ (act (ClassAdmissibility.ad μ) ψ) = ∑ y ∈ μ.support, μ y * ip φ (fun g => ψ (g * y⁻¹)) := by
    unfold ip
    rw [← Finset.sum_congr rfl fun y _ => integral_const_mul (μ y) _, ← integral_finset_sum _ fun y _ => (I2 y⁻¹).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show φ g * conj (act (ClassAdmissibility.ad μ) ψ g) = _
    rw [act_ad]
    unfold Finsupp.sum
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp; ring
  rw [L, Rr]
  exact Finset.sum_congr rfl fun y _ => by rw [(ipT k f φ ψ hφ hψ).2.1 y]

end GeneralLinearForms.Proofs₂.InnerProductAdjoint
