import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.ConvolutionVector

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ groupNorm_ge_one Bn_bn_self groupNorm_continuous)
open GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula (L L_apply)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

abbrev PlaceWord (ι : Type) (n : ℕ) : Type := List (ι × Fin n × Fin n × Bool)

structure Hy (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop where
  tr : ∀ v ∈ 𝒱, ∀ y, RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) v ∈ 𝒱
  sm : ∀ v ∈ 𝒱, IsSmoothAtInfinity₄ A v
  dm : ∀ v ∈ 𝒱, ∀ (i : ι) (p : Fin n × Fin n × Bool), vectorDerivative (RepresentationAtInfinitePlace A i) p v ∈ 𝒱
  dl : ∀ v ∈ 𝒱, ∀ (i : ι) (p : Fin n × Fin n × Bool), ⇑(vectorDerivative (RepresentationAtInfinitePlace A i) p v) = lie (jA A i) (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)) v
  dd : ∀ v ∈ 𝒱, ∀ (i : ι) (p : Fin n × Fin n × Bool) (g : GL (Fin n) 𝕜), HasDerivAt (fun t : ℝ => RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v) (RepresentationAtInfinitePlace A i g (vectorDerivative (RepresentationAtInfinitePlace A i) p v)) 0
  nb : ∀ (i : ι) (N : ℕ), ∃ (K : ℝ) (M' : ℕ), ∀ v ∈ 𝒱, ∀ (B : ℝ) (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → DerivativeWordsBound A N v B → DerivativeWordsBound A N (RepresentationAtInfinitePlace A i g v) (K * C ^ M' * B)
  ct : ∀ (i : ι) (w : PlaceWord ι n), ∀ v ∈ 𝒱, ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Mx n 𝕜 => if h : IsUnit (of y) then archVectorDerivWord A w (RepresentationAtInfinitePlace A i h.unit v) else 0) {y | IsUnit (of y)}

variable {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

theorem Hy.wm (H : Hy A 𝒱) (w : PlaceWord ι n) : ∀ v ∈ 𝒱, archVectorDerivWord A w v ∈ 𝒱 := by
  induction w with
  | nil => intro v hv; exact hv
  | cons p w ih => intro v hv; exact H.dm _ (ih v hv) p.1 p.2

theorem Hy.wf (H : Hy A 𝒱) (w : PlaceWord ι n) : ∀ v ∈ 𝒱, ⇑(archVectorDerivWord A w v) = archVectorFieldWord A w v := by
  induction w with
  | nil => intro v _; rfl
  | cons p w ih =>
    intro v hv
    show ⇑(vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v)) = lie (jA A p.1) _ (archVectorFieldWord A w v)
    rw [H.dl _ (H.wm w v hv), ih v hv]

theorem Hy.rm (H : Hy A 𝒱) (i : ι) (h : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) (hv : v ∈ 𝒱) : RepresentationAtInfinitePlace A i h v ∈ 𝒱 := H.tr v hv _

theorem Hy.na (H : Hy A 𝒱) (v : AdelicBoundedContinuous k n) (hv : v ∈ 𝒱) (N : ℕ) : ∃ B, DerivativeWordsBound A N v B := by
  have h1 : ∀ w : PlaceWord ι n, ∃ C, ∀ g, ‖archVectorFieldWord A w v g‖ ≤ C := fun w => (H.sm v hv w).2.1
  choose C hC using h1
  have hf := List.finite_length_le (ι × Fin n × Fin n × Bool) N
  refine ⟨∑ w ∈ hf.toFinset, |C w|, fun w hw g => ?_⟩
  refine ((hC w g).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (hf.mem_toFinset.2 hw)

theorem Hy.yb (H : Hy A 𝒱) (i : ι) (v : AdelicBoundedContinuous k n) (hv : v ∈ 𝒱) (N : ℕ) : ∃ (K : ℝ) (r : ℕ), ∀ w : PlaceWord ι n, w.length ≤ N → ∀ h, ‖archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v)‖ ≤ K * bn h ^ r := by
  obtain ⟨K, r, h1⟩ := H.nb i N
  obtain ⟨B, hB⟩ := H.na v hv N
  refine ⟨K * B, r, fun w hw h => ?_⟩
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  intro g
  have := h1 v hv B h (bn h) (groupNorm_ge_one h) (Bn_bn_self h) hB w hw g
  rw [H.wf w _ (H.rm i h v hv)]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem Hy.yc (H : Hy A 𝒱) (i : ι) (v : AdelicBoundedContinuous k n) (hv : v ∈ 𝒱) (w : PlaceWord ι n) : Continuous fun h => archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v) := by
  have h1 := (H.ct i w v hv).continuousOn.comp_continuous isOpenEmbedding_vl₂.continuous (fun h => (h.isUnit : IsUnit (of (vl h))))
  refine h1.congr fun h => ?_
  have hu : IsUnit (of (vl h)) := h.isUnit
  show (if h' : IsUnit (of (vl h)) then archVectorDerivWord A w (RepresentationAtInfinitePlace A i h'.unit v) else 0) = _
  rw [dif_pos hu]
  congr 3
  exact Units.ext rfl

def eu (p : Fin n × Fin n × Bool) (t : ℝ) : GL (Fin n) 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit

theorem oneParameter_zero (p : Fin n × Fin n × Bool) : (eu p 0 : GL (Fin n) 𝕜) = 1 := by
  refine Units.ext ?_
  simp [eu]

theorem oneParameter_add (p : Fin n × Fin n × Bool) (t s : ℝ) : (eu p (t + s) : GL (Fin n) 𝕜) = eu p t * eu p s := by
  refine Units.ext ?_
  simp only [eu, IsUnit.unit_spec, Units.val_mul]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
  push_cast
  rfl

theorem Hy.dt (H : Hy A 𝒱) (j : ι) (p : Fin n × Fin n × Bool) (y : AdelicBoundedContinuous k n) (hy : y ∈ 𝒱) (t : ℝ) :
    HasDerivAt (fun t : ℝ => RepresentationAtInfinitePlace A j (eu p t) y) (RepresentationAtInfinitePlace A j (eu p t) (vectorDerivative (RepresentationAtInfinitePlace A j) p y)) t := by
  have h1 : HasDerivAt (fun s : ℝ => RepresentationAtInfinitePlace A j (eu p t * eu p s) y) (RepresentationAtInfinitePlace A j (eu p t) (vectorDerivative (RepresentationAtInfinitePlace A j) p y)) (t - t) := by
    rw [sub_self]; exact H.dd y hy j p (eu p t)
  have h2 := h1.comp_sub_const t t
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [← oneParameter_add]
  congr 3
  ring

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
