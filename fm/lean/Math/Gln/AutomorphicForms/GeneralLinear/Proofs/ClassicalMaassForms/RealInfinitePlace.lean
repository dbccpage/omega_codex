import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.InfinitePlaceReal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ClassicalMaassForms

theorem false_of_ringEquiv_complex_real (e : ℂ ≃+* ℝ) : False := by
  have h : e Complex.I * e Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (e Complex.I)]

theorem main : InfinitesimalCharacterAtRealPlace := by
  intro k _ _ _ n τ j hj
  have e0 : (InfinitePlace.mk τ).Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _)
  refine ⟨⟨e0, hj e0⟩, fun φ l => ⟨fun h => ?_, fun h => ⟨fun e => ?_, fun e _ _ => ?_⟩⟩⟩
  · rw [hj e0]; exact h.1 e0
  · rw [← hj e]; exact h
  · exact (false_of_ringEquiv_complex_real (e.symm.trans e0)).elim

end GeneralLinearForms.Proofs₂.InfinitePlaceReal
