import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.IntegrandBound

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r m : ℕ} {S : Type} [TopologicalSpace S]
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
variable (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν] (μ₁ : Measure (Fin r → 𝕜)) [SFinite μ₁]
  [IsFiniteMeasureOnCompacts μ₁] (μ₂ : Measure (Fin r → Fin m → 𝕜)) [SFinite μ₂] [IsFiniteMeasureOnCompacts μ₂]

theorem continuousOn_integrand_torus_ne_zero (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (s : S) :
    ContinuousOn (ParametrisedIntegrand Φ s) {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} :=
  (continuousOn_parametrisedIntegrand Φ hΦ).comp (f := fun p : IntegrationDomain 𝕜 r m => (s, p)) (by fun_prop) fun p hp => hp

theorem openU : IsOpen {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} := by
  have : {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} = ⋂ i, {p | p.1.2 i ≠ 0} := by ext p; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)) continuous_const

theorem aestronglyMeasurable_parametrisedIntegrand (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (s : S) :
    AEStronglyMeasurable (ParametrisedIntegrand Φ s) ((ν.prod μ₁).prod μ₂) := by
  have hs : MeasurableSet {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} := openU.measurableSet
  have h1 := (aestronglyMeasurable_indicator_iff hs).2
    ((continuousOn_integrand_torus_ne_zero Φ hΦ s).aestronglyMeasurable (μ := (ν.prod μ₁).prod μ₂) hs)
  have h2 : Set.indicator {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} (ParametrisedIntegrand Φ s) = ParametrisedIntegrand Φ s := by
    rw [Set.indicator_eq_self]
    intro p hp
    by_contra h
    exact hp (by unfold ParametrisedIntegrand inI; exact dif_neg h)
  rwa [h2] at h1

theorem ae_unitary_prod_prod (hae : ∀ᵐ o ∂ν, IsUnitaryGL o) : ∀ᵐ p ∂((ν.prod μ₁).prod μ₂), IsUnitaryGL p.1.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := ν.prod μ₁) (ν := μ₂)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ₁)).ae hae)

theorem bdJ (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (hae : ∀ᵐ o ∂ν, IsUnitaryGL o)
    (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (hS : Sp Φ) (A : Set S) (hA : IsCompact A) :
    ∃ C : ℝ, ∀ᵐ p ∂((ν.prod μ₁).prod μ₂), ∀ s ∈ A, ‖ParametrisedIntegrand Φ s p‖ ≤ (CompactBox₂ 𝕜 r m).indicator (fun _ => C) p := by
  obtain ⟨C, hC⟩ := parametrisedIntegrand_bounded_on_compact hK Φ hΦ A hA
  refine ⟨C, (ae_unitary_prod_prod ν μ₁ μ₂ hae).mono fun p hp s hs => ?_⟩
  by_cases h : p ∈ CompactBox₂ 𝕜 r m
  · rw [Set.indicator_of_mem h]; exact hC s hs p h
  · rw [Set.indicator_of_notMem h, parametrisedIntegrand_eq_zero_of_notMem hS s p hp h, norm_zero]

theorem int_ind (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (C : ℝ) :
    Integrable ((CompactBox₂ 𝕜 r m).indicator fun _ => C) ((ν.prod μ₁).prod μ₂) :=
  (integrable_indicator_iff (isCompact_Kc₂ hK).isClosed.measurableSet).2
    (integrableOn_const (isCompact_Kc₂ hK).measure_lt_top.ne)

theorem integrable_parametrisedIntegrand (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (hae : ∀ᵐ o ∂ν, IsUnitaryGL o)
    (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (hS : Sp Φ) (s : S) :
    Integrable (ParametrisedIntegrand Φ s) ((ν.prod μ₁).prod μ₂) := by
  obtain ⟨C, hC⟩ := bdJ ν μ₁ μ₂ hK hae Φ hΦ hS {s} isCompact_singleton
  exact (int_ind ν μ₁ μ₂ hK C).mono' (aestronglyMeasurable_parametrisedIntegrand ν μ₁ μ₂ Φ hΦ s) (hC.mono fun p hp => hp s rfl)

theorem differentiable_integral_parametrisedIntegrand (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (hae : ∀ᵐ o ∂ν, IsUnitaryGL o)
    (Φ Φ' : ℂ × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hS : Sp Φ) (hS' : Sp Φ') (hd : ∀ s x Y, HasDerivAt (fun s => Φ (s, x, Y)) (Φ' (s, x, Y)) s) :
    Differentiable ℂ fun s => ∫ p, ParametrisedIntegrand Φ s p ∂((ν.prod μ₁).prod μ₂) := by
  intro s₀
  obtain ⟨C, hC⟩ := bdJ ν μ₁ μ₂ hK hae Φ' hΦ' hS' (Metric.closedBall s₀ 1) (isCompact_closedBall _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s p => ParametrisedIntegrand Φ s p)
    (F' := fun s p => ParametrisedIntegrand Φ' s p) (Metric.closedBall_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => aestronglyMeasurable_parametrisedIntegrand ν μ₁ μ₂ Φ hΦ s) (integrable_parametrisedIntegrand ν μ₁ μ₂ hK hae Φ hΦ hS s₀)
    (aestronglyMeasurable_parametrisedIntegrand ν μ₁ μ₂ Φ' hΦ' s₀) hC (int_ind ν μ₁ μ₂ hK C)
    (Eventually.of_forall fun p s _ => ?_)).2.differentiableAt
  unfold ParametrisedIntegrand inI
  split_ifs with h
  · exact (hd s _ _).mul_const _
  · exact hasDerivAt_const _ _

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
