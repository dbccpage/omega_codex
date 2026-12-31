import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → St_Etw → GoodSpaceTwist := by
  intro hln hE k _ _ _ n P u ⟨hc, hR, hI⟩
  have hmul : ∀ g y : G k n, lnd (g * y) = lnd g + lnd y := fun g y => by
    simp only [lnd, map_mul, (hln k).mul]
  have hcont : ∀ r : ℝ, Continuous fun g : G k n => exp (r * lnd g * I) := fun r => by
    have := (hE k n r (fun _ => 1)).1 continuous_const
    unfold ClassicalMaassForms.tw at this
    simpa using this
  let E : AdelicBoundedContinuous k n := BoundedContinuousFunction.ofNormedAddCommGroup (fun g : G k n => exp (((-u : ℝ) : ℂ) * lnd g * I)) (hcont (-u)) 1 (fun g => by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I])
  have hEa : ∀ g, E g = exp (((-u : ℝ) : ℂ) * lnd g * I) := fun g => rfl
  let T : AdelicBoundedContinuous k n →ₗ[ℂ] AdelicBoundedContinuous k n := LinearMap.mulRight ℂ E
  have hT : ∀ w g, T w g = w g * exp (((-u : ℝ) : ℂ) * lnd g * I) := fun w g => rfl
  have hTc : Continuous T := continuous_id.mul continuous_const
  refine ⟨P.comap T, ⟨hc.preimage hTc, ?_, ?_⟩, ?_⟩
  · intro w hw y
    have : T (RankinSelbergDefinitions.RightTranslationOperator₂ y w) = exp ((u : ℂ) * lnd y * I) • RankinSelbergDefinitions.RightTranslationOperator₂ y (T w) := by
      ext g
      have e1 : (RankinSelbergDefinitions.RightTranslationOperator₂ y (T w)) g = T w (g * y) := rfl
      have e2 : (RankinSelbergDefinitions.RightTranslationOperator₂ y w) g = w (g * y) := rfl
      rw [BoundedContinuousFunction.smul_apply, e1, hT, hT, e2, hmul, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [Submodule.mem_comap, this]
    exact P.smul_mem _ (hR _ hw y)
  · intro w hw β hβ hβs w' hw'
    refine hI (T w) hw (fun y => β y * exp ((u : ℂ) * lnd y * I)) (hβ.mul (hcont u)) hβs.mul_right (T w') ?_
    intro g
    rw [hT, hw', mul_comm, ← integral_const_mul]
    congr 1
    funext y
    rw [hT, hmul]
    have : exp ((u : ℂ) * lnd y * I) * exp (((-u : ℝ) : ℂ) * ((lnd g + lnd y : ℝ) : ℂ) * I) = exp (((-u : ℝ) : ℂ) * lnd g * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← this]
    ring
  · intro w w' h
    have : T w' = w := by
      ext g
      rw [hT, h]
      exact congrFun (hE k n u w).2.2.1 g
    rw [Submodule.mem_comap, this]

end GeneralLinearForms.Proofs₂.TwistedKernel
