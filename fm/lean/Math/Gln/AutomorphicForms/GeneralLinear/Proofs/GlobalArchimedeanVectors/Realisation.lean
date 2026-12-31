import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.SelfAdjointConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : ArchimedeanModels.RieszRepresentationWithSmoothing → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.GodementBound → KernelsHeckeCharacters.St_sa2 → GlobalArchimedeanVectors.RieszRepresentationCuspidalSpace := by
  intro rzP slz god sa2 k _ _ _ n M α V Λ hn K hcl hV
  haveI : IsFiniteMeasure (mu0 k n) := (slz k n hn).1
  obtain ⟨A, C, hC0, hA, hb, hs⟩ := exA god sa2 hn K V hV
  set c := ‖BoundedContinuousFunction.toLp 2 (mu0 k n) ℝ (BoundedContinuousFunction.const (G k n) (1 : ℝ))‖ with hc
  obtain ⟨p, hp, hpe, -⟩ := rzP (G k n) (mu0 k n) V V A A (Λ.toLinearMap ∘ₗ V.subtype ∘ₗ A) C ((‖Λ‖ * C * c) ^ 2) hcl le_rfl hC0 hb hs (by positivity)
    (fun b => by
      rw [← GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness.nsq, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((Λ.le_opNorm (A b).1).trans ?_) 2
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hb b).trans (mul_le_mul_of_nonneg_left (GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness.l1 _ b.1) hC0)) (norm_nonneg _))
  refine ⟨p, hp, fun w hw w' hw' => ?_⟩
  have e : w' = (A (A ⟨w, hw⟩)).1 := DFunLike.coe_injective (by rw [hw', hA, hA])
  rw [e]
  exact (hpe ⟨w, hw⟩).symm

end GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation
