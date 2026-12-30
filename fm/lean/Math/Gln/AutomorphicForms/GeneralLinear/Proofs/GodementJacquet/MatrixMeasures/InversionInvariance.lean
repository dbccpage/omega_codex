import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.PrincipalSeriesZetaIntegrals

open MeasureTheory Measure Set
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.HaarInversionInvariance
open GeneralLinearForms.GodementJacquet

theorem isOpenEmbedding_generalLinearGroup_val {K : Type} [NormedField K] [ProperSpace K] {n : ℕ} :
    Topology.IsOpenEmbedding (Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K) := by
  let N : NormedRing (Matrix (Fin n) (Fin n) K) := Matrix.linftyOpNormedRing
  have : @CompleteSpace (Matrix (Fin n) (Fin n) K) N.toPseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → K))
  exact (Units.isOpenEmbedding_val : Topology.IsOpenEmbedding (Units.val : (Matrix (Fin n) (Fin n) K)ˣ → _))

instance scGL {K : Type} [NormedField K] [ProperSpace K] {n : ℕ} : SecondCountableTopology (GL (Fin n) K) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) K) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → K))
  exact isOpenEmbedding_generalLinearGroup_val.isEmbedding.secondCountableTopology

theorem nu_inv {K : Type} [NormedField K] [ProperSpace K] {n : ℕ} {J : Subgroup (GL (Fin n) K)}
    {ν : Measure (GL (Fin n) K)} (h : IsHaarProbabilityOn J ν) (f : GL (Fin n) K → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ κ, f κ⁻¹ ∂ν = ∫⁻ κ, f κ ∂ν := by
  have := h.prob
  have hm : Measurable fun p : GL (Fin n) K × GL (Fin n) K => f (p.1 * p.2⁻¹) := hf.comp (by fun_prop)
  have h1 : ∀ y ∈ J, ∫⁻ x, f (x * y) ∂ν = ∫⁻ x, f x ∂ν := fun y hy => by
    conv_rhs => rw [← (h.inv y hy).2]
    rw [lintegral_map hf (measurable_mul_const y)]
  have h2 : ∀ x ∈ J, ∫⁻ y, f (x * y⁻¹) ∂ν = ∫⁻ y, f y⁻¹ ∂ν := fun x hx => by
    conv_lhs => rw [← (h.inv x hx).2]
    rw [lintegral_map (f := fun y => f (x * y⁻¹)) (hf.comp (continuous_const.mul continuous_inv).measurable)
      (measurable_mul_const x)]
    refine lintegral_congr fun y => ?_
    show f (x * (y * x)⁻¹) = f y⁻¹
    congr 1
    group
  calc ∫⁻ κ, f κ⁻¹ ∂ν = ∫⁻ x, ∫⁻ y, f (x * y⁻¹) ∂ν ∂ν := by
        rw [lintegral_congr_ae (h.ae.mono fun x hx => h2 x hx), lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ y, ∫⁻ x, f (x * y⁻¹) ∂ν ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ κ, f κ ∂ν := by
        rw [lintegral_congr_ae (h.ae.mono fun y hy => h1 _ (J.inv_mem hy)), lintegral_const, measure_univ, mul_one]

end GeneralLinearForms.Proofs₂.HaarInversionInvariance
