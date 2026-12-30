import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.TranslateSmooth

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothDerivativeStability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem derivedAction_mem (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k n)) (hc : IsClosed (𝒰 : Set (AdelicBoundedContinuous k n))) (hs : ∀ v ∈ 𝒰, ∀ x, RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v ∈ 𝒰)
    {v : AdelicBoundedContinuous k n} (hv : v ∈ 𝒰) (p : Fin n × Fin n × Bool) : vectorDerivative (RepresentationAtInfinitePlace A i) p v ∈ 𝒰 := by
  have h := range_deriv_subset_closure_span_image (𝕜 := ℝ) (fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v) dense_univ (Set.mem_range_self 0)
  have h2 : (Submodule.span ℝ ((fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v) '' Set.univ) : Set (AdelicBoundedContinuous k n)) ⊆ 𝒰 := by
    have : Submodule.span ℝ ((fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v) '' Set.univ) ≤ 𝒰.restrictScalars ℝ := by
      rw [Submodule.span_le]
      rintro _ ⟨t, _, rfl⟩
      exact hs v hv _
    exact this
  exact hc.closure_subset_iff.2 h2 h

theorem coe_derivedAction_eq_lie (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (p : Fin n × Fin n × Bool) :
    ⇑(vectorDerivative (RepresentationAtInfinitePlace A i) p v) = lie (jA A i) (RealBasisMatrix₂ 𝕜 p) v := by
  funext g
  exact (clm (BoundedContinuousFunction.evalCLM ℂ g) (der1 A i hv p)).deriv.symm

theorem smoothAt_place (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) : SmoothAt (jA A i) v := by
  intro g
  refine ⟨fun x => RankinSelbergDefinitions.orb v (P A i x) g, ?_, fun h => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x : V 𝕜 n => RankinSelbergDefinitions.orb v (P A i x)) (U 𝕜 n) :=
      ContDiffOn.comp hv (contDiff_affinePlaceMap A i).contDiffOn (fun x hx => P_unit A i x hx)
    exact ((BoundedContinuousFunction.evalCLM ℂ g).restrictScalars ℝ).contDiff.comp_contDiffOn h1
  · show _ = RankinSelbergDefinitions.orb v (P A i (vl h)) g
    rw [← Ri_eq_orb]; rfl

theorem lin (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v v' : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (hv' : IsSmoothVector₃ v') (p : Fin n × Fin n × Bool) (a : ℂ) :
    vectorDerivative (RepresentationAtInfinitePlace A i) p (a • v + v') = a • vectorDerivative (RepresentationAtInfinitePlace A i) p v + vectorDerivative (RepresentationAtInfinitePlace A i) p v' := by
  have h := ((der1 A i hv p).const_smul a).add (der1 A i hv' p)
  rw [derivedAction_eq_deriv, ← h.deriv]
  congr 1

theorem main : SmoothVectors₃.AllRightTranslationProperties → SmoothVectorsStableUnderDerivatives := by
  intro _ k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hC h𝒱
  have hs : ∀ v ∈ 𝒰, ∀ x, RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v ∈ 𝒰 := fun v hv => (hC.2 v hv).2.2.2
  have hd : ∀ v ∈ 𝒱, ∀ (i : ι) p, vectorDerivative (RepresentationAtInfinitePlace A i) p v ∈ 𝒱 := fun v hv i p =>
    (h𝒱 _).2 ⟨derivedAction_mem A i 𝒰 hC.1 hs ((h𝒱 v).1 hv).1 p, smooth_derivedAction A i ((h𝒱 v).1 hv).2 p⟩
  have hw : ∀ w, ∀ v ∈ 𝒱, archVectorDerivWord A w v ∈ 𝒱 ∧ archVectorFieldWord A w v = ⇑(archVectorDerivWord A w v) := by
    intro w v hv
    induction w with
    | nil => exact ⟨hv, rfl⟩
    | cons p w ih =>
      refine ⟨hd _ ih.1 p.1 p.2, ?_⟩
      show lie (jA A p.1) (RealBasisMatrix₂ 𝕜 p.2) (archVectorFieldWord A w v) = ⇑(vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v))
      rw [ih.2, coe_derivedAction_eq_lie A p.1 ((h𝒱 _).1 ih.1).2]
  intro v hv
  have sv := ((h𝒱 v).1 hv).2
  refine ⟨fun y => (h𝒱 _).2 ⟨hs v ((h𝒱 v).1 hv).1 y, Sm_Rt_jE sv y⟩, fun w => ?_, fun i p => ⟨hd v hv i p, coe_derivedAction_eq_lie A i sv p, fun g => ?_, fun v' hv' a => lin A i sv ((h𝒱 v').1 hv').2 p a⟩⟩
  · rw [(hw w v hv).2]
    exact ⟨(archVectorDerivWord A w v).continuous, ⟨‖archVectorDerivWord A w v‖, fun g => (archVectorDerivWord A w v).norm_coe_le_norm g⟩, fun i => smoothAt_place A i ((h𝒱 _).1 (hw w v hv).1).2⟩
  · have h := clm (RepresentationAtInfinitePlace A i g) (der1 A i sv p)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show RepresentationAtInfinitePlace A i (g * ex (RealBasisMatrix₂ 𝕜 p) t) v = _
    rw [map_mul]; rfl

end GeneralLinearForms.Proofs₂.SmoothDerivativeStability
