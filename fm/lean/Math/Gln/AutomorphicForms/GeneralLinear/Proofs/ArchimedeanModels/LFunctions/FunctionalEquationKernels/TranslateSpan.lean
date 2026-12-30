import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.KernelsForCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Embeddings

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (bd continuous_place_embedding)
open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (archProjection_archEmbedding comm_of)
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer (ginf_jE_eq_self placeProjection_placeInclusion)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem continuous_adelicPlaceComponent (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (gA A i : G k n → GL (Fin n) 𝕜) :=
  (GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ ((continuous_apply i).comp A.cont)).comp (GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_infinitePart₃)

theorem groupIntegral_equationKernel_mul_eq_zero [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hfk : KernelOperatorStatement) (μ : Measure 𝕜) (hSD : IsSelfDualMeasure μ) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (kL kR : 𝕜ˣ → ℂ) (hL : IsRapidDecayAtZeroAndInfinity kL) (hR : IsRapidDecayAtZeroAndInfinity kR)
    (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (C : ℝ) (hC : ∀ x, ‖W x‖ ≤ C) (h : FEk μ (MonoidHom.id _) kL kR W) (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) :
    GeneralLinearIntegral μ (fun x => FunctionalEquationKernelDifference μ kL kR a Ψ x * W x) = 0 := by
  have h1 : FEk μ (jA A i) kL kR (fun g : G k n => W (gA A i g)) := by
    intro a Ψ g
    have := h a Ψ (gA A i g)
    simpa only [map_mul, archProjection_archEmbedding, MonoidHom.id_apply] using this
  have h2 := (((hfk k 𝕜 μ ι A n i kL kR hSD hL hR).2 _ (hW.comp (continuous_adelicPlaceComponent A i)) ⟨C, fun g => hC _⟩).1 h1) a Ψ 1
  unfold cJ at h2
  simpa only [Function.comp_apply, map_mul, archProjection_archEmbedding, map_one, one_mul] using h2

variable [AdeleTopologyProperties k]

theorem integrable_mul_conj_boundedContinuous [IsFiniteMeasure (mu0 k n)] (v v' : AdelicBoundedContinuous k n) : Integrable (fun g => v g * conj (v' g)) (mu0 k n) :=
  Integrable.of_bound ((v.continuous.mul (Complex.continuous_conj.comp v'.continuous)).aestronglyMeasurable) (‖v‖ * ‖v'‖)
    (Eventually.of_forall fun g => bd v v' _ _)

theorem continuous_innerProduct_translate {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [IsFiniteMeasure (mu0 k n)] (v v' : AdelicBoundedContinuous k n) (τ : X → G k n) (hτ : Continuous τ) :
    Continuous fun x => ip (fun g => v (g * τ x)) v' := by
  unfold ip
  refine continuous_of_dominated (bound := fun _ => ‖v‖ * ‖v'‖) (fun x => ?_) (fun x => Eventually.of_forall fun g => bd v v' _ _)
    (integrable_const _) (Eventually.of_forall fun g => ?_)
  · exact ((v.continuous.comp (continuous_id.mul continuous_const)).mul (Complex.continuous_conj.comp v'.continuous)).aestronglyMeasurable
  · exact (v.continuous.comp (continuous_const.mul hτ)).mul continuous_const

theorem continuous_ip_right₂ [IsFiniteMeasure (mu0 k n)] (v : AdelicBoundedContinuous k n) : Continuous fun b : AdelicBoundedContinuous k n => ip v b := by
  unfold ip
  refine continuous_iff_continuousAt.2 fun b₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => ‖v‖ * (‖b₀‖ + 1)) (Eventually.of_forall fun b => (integrable_mul_conj_boundedContinuous v b).1) ?_ (integrable_const _)
    (Eventually.of_forall fun g => ?_)
  · filter_upwards [Metric.ball_mem_nhds b₀ one_pos] with b hb
    refine Eventually.of_forall fun g => (bd v b g g).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have : ‖b - b₀‖ < 1 := by rwa [← dist_eq_norm]
    calc ‖b‖ = ‖b₀ + (b - b₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖b₀‖ + ‖b - b₀‖ := norm_add_le _ _
      _ ≤ ‖b₀‖ + 1 := by linarith
  · exact (continuous_const.mul (Complex.continuous_conj.comp (continuous_eval_const g))).continuousAt

def ClosedTranslateSpan (φ : AdelicBoundedContinuous k n) : Submodule ℂ (AdelicBoundedContinuous k n) := (Submodule.span ℂ (Set.range fun y : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE y) φ)).topologicalClosure

theorem rightTranslate_rightTranslate₁₄ (x y : G k n) (φ : AdelicBoundedContinuous k n) : RightTranslationOperator₂ x (RightTranslationOperator₂ y φ) = RightTranslationOperator₂ (x * y) φ := by
  ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂, mul_assoc]

theorem self_mem_closedTranslateSpan (φ : AdelicBoundedContinuous k n) : φ ∈ ClosedTranslateSpan φ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂]⟩)

theorem Rt_jE_mem_YY (φ : AdelicBoundedContinuous k n) (x : GL (Fin n) (EE k)) (v : AdelicBoundedContinuous k n) (hv : v ∈ ClosedTranslateSpan φ) : RightTranslationOperator₂ (jE x) v ∈ ClosedTranslateSpan φ := by
  have hm : ∀ b ∈ Submodule.span ℂ (Set.range fun y : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE y) φ), RightTranslationOperator₂ (jE x) b ∈ Submodule.span ℂ (Set.range fun y : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE y) φ) := by
    intro b hb
    have : (Submodule.span ℂ (Set.range fun y : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE y) φ)).map (RightTranslationOperator₂ (jE x) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n).toLinearMap ≤ Submodule.span ℂ (Set.range fun y : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE y) φ) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨x * y, by simp only [ContinuousLinearMap.coe_coe]; rw [rightTranslate_rightTranslate₁₄, map_mul]⟩
    exact this ⟨b, hb, rfl⟩
  exact map_mem_closure (RightTranslationOperator₂ (jE x)).continuous hv hm

theorem ip_eq_zero_of_mem_YY [IsFiniteMeasure (mu0 k n)] (φ v : AdelicBoundedContinuous k n) (h : ∀ y : GL (Fin n) (EE k), ip v (RightTranslationOperator₂ (jE y) φ) = 0) : ∀ b ∈ ClosedTranslateSpan φ, ip v b = 0 := by
  have hcl : IsClosed {b : AdelicBoundedContinuous k n | ip v b = 0} := isClosed_eq (continuous_ip_right₂ v) continuous_const
  refine fun b hb => closure_minimal (t := {b : AdelicBoundedContinuous k n | ip v b = 0}) (fun b hb => ?_) hcl hb
  refine Submodule.span_induction (p := fun (b : AdelicBoundedContinuous k n) _ => ip (v : G k n → ℂ) (b : G k n → ℂ) = 0) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨y, rfl⟩; exact h y
  · simp [ip]
  · intro b b' _ _ e e'
    unfold ip at *
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, mul_add]
    rw [integral_add (integrable_mul_conj_boundedContinuous v b) (integrable_mul_conj_boundedContinuous v b'), e, e', add_zero]
  · intro c b _ e
    unfold ip at *
    have : ∀ g, v g * conj ((c • b) g) = conj c * (v g * conj (b g)) := fun g => by
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, map_mul]; ring
    simp only [this]
    rw [integral_const_mul, e, mul_zero]

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
