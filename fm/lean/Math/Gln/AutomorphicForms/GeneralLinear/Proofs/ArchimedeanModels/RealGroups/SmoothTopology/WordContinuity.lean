import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.OneParameterDerivative
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.JointContinuity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedLinearContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (Hy PlaceWord rightTranslate_mul₁₁)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one Bn_bn_self groupNorm_continuous)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ} {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

def Lin (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop :=
  ∀ v ∈ 𝒱, ∀ (i : ι) (p : Fin n × Fin n × Bool), ∀ v' ∈ 𝒱, ∀ a : ℂ, vectorDerivative (RepresentationAtInfinitePlace A i) p (a • v + v') = a • vectorDerivative (RepresentationAtInfinitePlace A i) p v + vectorDerivative (RepresentationAtInfinitePlace A i) p v'

theorem word_smul_add (H : Hy A 𝒱) (hl : Lin A 𝒱) (w : PlaceWord ι n) : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ a : ℂ, archVectorDerivWord A w (a • v + v') = a • archVectorDerivWord A w v + archVectorDerivWord A w v' := by
  induction w with
  | nil => intro v _ v' _ a; rfl
  | cons p w ih =>
    intro v hv v' hv' a
    show vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w (a • v + v')) = a • vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v) + vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v')
    rw [ih v hv v' hv' a, hl _ (H.wm w v hv) p.1 p.2 _ (H.wm w v' hv') a]

theorem word_sub (H : Hy A 𝒱) (hl : Lin A 𝒱) (w : PlaceWord ι n) {v v' : AdelicBoundedContinuous k n} (hv : v ∈ 𝒱) (hv' : v' ∈ 𝒱) : archVectorDerivWord A w (v - v') = archVectorDerivWord A w v - archVectorDerivWord A w v' := by
  have := word_smul_add H hl w v' hv' v hv (-1)
  rw [show v - v' = (-1 : ℂ) • v' + v by simp [sub_eq_neg_add], this]
  simp [sub_eq_neg_add]

def WordDistance (A : UniformInfinitePlaces k 𝕜 ι) (N : ℕ) (u u0 : AdelicBoundedContinuous k n) : ℝ := ∑ w ∈ (List.finite_length_le (ι × Fin n × Fin n × Bool) N).toFinset, ‖archVectorDerivWord A w u - archVectorDerivWord A w u0‖

theorem naB (H : Hy A 𝒱) (hl : Lin A 𝒱) (N : ℕ) {u u0 : AdelicBoundedContinuous k n} (hu : u ∈ 𝒱) (hu0 : u0 ∈ 𝒱) : DerivativeWordsBound A N (u - u0) (WordDistance A N u u0) := by
  intro w hw g
  rw [← H.wf w _ (𝒱.sub_mem hu hu0), word_sub H hl w hu hu0]
  refine ((archVectorDerivWord A w u - archVectorDerivWord A w u0).norm_coe_le_norm g).trans ?_
  exact Finset.single_le_sum (f := fun w => ‖archVectorDerivWord A w u - archVectorDerivWord A w u0‖) (fun _ _ => norm_nonneg _) ((List.finite_length_le _ N).mem_toFinset.2 hw)

variable {Ω : Type} [TopologicalSpace Ω]

theorem continuous_BN_left (N : ℕ) {U : Ω → AdelicBoundedContinuous k n} (hc : ∀ w, Continuous fun o => archVectorDerivWord A w (U o)) (u0 : AdelicBoundedContinuous k n) : Continuous fun o => WordDistance A N (U o) u0 :=
  continuous_finsetSum _ fun w _ => ((hc w).sub continuous_const).norm

theorem BN_self_eq_zero (N : ℕ) (u : AdelicBoundedContinuous k n) : WordDistance A N u u = 0 := by simp [WordDistance]

theorem cont_tau (H : Hy A 𝒱) (hl : Lin A 𝒱) {τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ} (hτ : Ctv (DerivativeWordsBound A) 𝒱 τ) {U : Ω → AdelicBoundedContinuous k n} (hU : ∀ o, U o ∈ 𝒱)
    (hc : ∀ w, Continuous fun o => archVectorDerivWord A w (U o)) : Continuous fun o => τ (U o) := by
  obtain ⟨N, C, h⟩ := hτ
  rw [continuous_iff_continuousAt]
  intro o0
  have hB : Tendsto (fun o => C * WordDistance A N (U o) (U o0)) (𝓝 o0) (𝓝 0) := by
    have hc1 : Continuous fun o => C * WordDistance A N (U o) (U o0) := continuous_const.mul (continuous_BN_left (A := A) N hc (U o0))
    have := hc1.tendsto o0
    rwa [BN_self_eq_zero, mul_zero] at this
  have h1 : Tendsto (fun o => τ (U o) - τ (U o0)) (𝓝 o0) (𝓝 0) :=
    squeeze_zero_norm (fun o => by rw [← map_sub]; exact h _ (𝒱.sub_mem (hU o) (hU o0)) _ (naB H hl N (hU o) (hU o0))) hB
  exact tendsto_sub_nhds_zero_iff.1 h1

theorem cont_step (H : Hy A 𝒱) (hl : Lin A 𝒱) (i : ι) {γ : Ω → GL (Fin n) 𝕜} (hγ : Continuous γ) {U : Ω → AdelicBoundedContinuous k n} (hU : ∀ o, U o ∈ 𝒱)
    (hc : ∀ w, Continuous fun o => archVectorDerivWord A w (U o)) (w : PlaceWord ι n) : Continuous fun o => archVectorDerivWord A w (RepresentationAtInfinitePlace A i (γ o) (U o)) := by
  obtain ⟨K, r, h⟩ := H.nb i w.length
  rw [continuous_iff_continuousAt]
  intro o0
  have hB : Tendsto (fun o => K * bn (γ o) ^ r * WordDistance A w.length (U o) (U o0)) (𝓝 o0) (𝓝 0) := by
    have hc1 : Continuous fun o => K * bn (γ o) ^ r * WordDistance A w.length (U o) (U o0) :=
      (continuous_const.mul ((groupNorm_continuous.comp hγ).pow r)).mul (continuous_BN_left (A := A) w.length hc (U o0))
    have := hc1.tendsto o0
    rwa [BN_self_eq_zero, mul_zero] at this
  have h1 : Tendsto (fun o => archVectorDerivWord A w (RepresentationAtInfinitePlace A i (γ o) (U o - U o0))) (𝓝 o0) (𝓝 0) := by
    refine squeeze_zero_norm (fun o => ?_) hB
    have hd := 𝒱.sub_mem (hU o) (hU o0)
    rw [BoundedContinuousFunction.norm_le_of_nonempty]
    intro g
    rw [H.wf w _ (H.rm i _ _ hd)]
    exact h _ hd _ (γ o) (bn (γ o)) (groupNorm_ge_one _) (Bn_bn_self _) (naB H hl _ (hU o) (hU o0)) w le_rfl g
  have h2 : Tendsto (fun o => archVectorDerivWord A w (RepresentationAtInfinitePlace A i (γ o) (U o0))) (𝓝 o0) (𝓝 (archVectorDerivWord A w (RepresentationAtInfinitePlace A i (γ o0) (U o0)))) :=
    ((H.yc i (U o0) (hU o0) w).comp hγ).tendsto o0
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun o => ?_
  rw [map_sub, word_sub H hl w (H.rm i _ _ (hU o)) (H.rm i _ _ (hU o0)), sub_add_cancel]

theorem cont_list (H : Hy A 𝒱) (hl : Lin A 𝒱) {v : AdelicBoundedContinuous k n} (hv : v ∈ 𝒱) (l : List ι) :
    (∀ o : ι → GL (Fin n) 𝕜, RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v ∈ 𝒱) ∧
    ∀ w, Continuous fun o : ι → GL (Fin n) 𝕜 => archVectorDerivWord A w (RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v) := by
  induction l with
  | nil =>
    have e : RankinSelbergDefinitions.RightTranslationOperator₂ (1 : G k n) v = v := by ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂]
    simp only [List.map_nil, List.prod_nil, e]
    exact ⟨fun _ => hv, fun w => continuous_const⟩
  | cons i l ih =>
    have e : ∀ o : ι → GL (Fin n) 𝕜, RankinSelbergDefinitions.RightTranslationOperator₂ (((i :: l).map fun i => jA A i (o i)).prod) v = RepresentationAtInfinitePlace A i (o i) (RankinSelbergDefinitions.RightTranslationOperator₂ ((l.map fun i => jA A i (o i)).prod) v) := fun o => by
      rw [List.map_cons, List.prod_cons, rightTranslate_mul₁₁]; rfl
    simp only [e]
    exact ⟨fun o => H.rm i _ _ (ih.1 o), fun w => cont_step H hl i (continuous_apply i) ih.1 ih.2 w⟩

end GeneralLinearForms.Proofs₂.IteratedLinearContinuity
