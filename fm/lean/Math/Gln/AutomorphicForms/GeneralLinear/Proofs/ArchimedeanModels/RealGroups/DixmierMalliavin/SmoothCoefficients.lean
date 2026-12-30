import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

section cal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Good (K : Set E) (c : E → ℂ) : Prop := ContDiff ℝ ∞ c ∧ tsupport c ⊆ K

theorem good_zero (K : Set E) : Good K (fun _ => 0) := ⟨contDiff_const, by
  have : tsupport (fun _ : E => (0 : ℂ)) = ∅ := by simp [tsupport, Function.support]
  rw [this]; exact Set.empty_subset _⟩

theorem Good.add {K : Set E} {c c' : E → ℂ} (h : Good K c) (h' : Good K c') : Good K (fun y => c y + c' y) :=
  ⟨h.1.add h'.1, (tsupport_add c c').trans (Set.union_subset h.2 h'.2)⟩

theorem Good.ev {K U : Set E} {c : E → ℂ} (h : Good K c) (hK : K ⊆ U) {x : E} (hx : x ∉ U) : c =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (hK (h.2 h'))

theorem Good.mul {K U : Set E} (hU : IsOpen U) (hK : K ⊆ U) {c Ψ : E → ℂ} {m : WithTop ℕ∞} (hm : m ≤ ∞) (h : Good K c) (hΨ : ContDiffOn ℝ m Ψ U) :
    ContDiff ℝ m (fun y => c y * Ψ y) ∧ tsupport (fun y => c y * Ψ y) ⊆ K := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, (tsupport_mul_subset_left (f := c) (g := Ψ)).trans h.2⟩
  by_cases hx : x ∈ U
  · exact ((h.1.of_le hm).contDiffAt).mul (hΨ.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h.ev hK hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

theorem Good.D {K : Set E} {c : E → ℂ} (h : Good K c) (v : E) : Good K (D v c) := by
  refine ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  refine (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ (f := c)).trans h.2)
  intro x hx h0
  apply hx
  show fderiv ℝ c x v = 0
  rw [h0]; rfl

theorem D_mul' {K U : Set E} (hU : IsOpen U) (hK : K ⊆ U) {c Ψ : E → ℂ} (h : Good K c) (hΨ : ContDiffOn ℝ ∞ Ψ U) (v x : E) :
    D v (fun y => c y * Ψ y) x = D v c x * Ψ x + c x * D v Ψ x := by
  by_cases hx : x ∈ U
  · exact D_mul hU h.1.contDiffOn hΨ v hx
  · have h0 := h.ev hK hx
    have h1 : (fun y => c y * Ψ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [h0] with y hy
      simp only [hy, Pi.zero_apply, zero_mul]
    have e1 : D v (fun y => c y * Ψ y) x = 0 := by
      show fderiv ℝ _ x v = 0
      rw [h1.fderiv_eq]; simp
    have e2 : D v c x = 0 := by
      show fderiv ℝ _ x v = 0
      rw [h0.fderiv_eq]; simp
    rw [e1, e2, h0.eq_of_nhds]; simp
end cal

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

section inv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] [DecidableEq ι] {m : WithTop ℕ∞}
  (A : E → Matrix ι ι 𝕜) (h : ∀ i j, ContDiff ℝ m fun x => A x i j)
include h

theorem contDiff_det_matrixFun : ContDiff ℝ m fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_adjugate_apply (p q : ι) : ContDiff ℝ m fun x => (A x).adjugate p q := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_matrixFun _ fun i j => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact h i j

theorem contDiffOn_inv_apply (s : Set E) (hs : ∀ x ∈ s, (A x).det ≠ 0) (p q : ι) : ContDiffOn ℝ m (fun x => (A x)⁻¹ p q) s := by
  have : (fun x => (A x)⁻¹ p q) = fun x => ((A x).det)⁻¹ * (A x).adjugate p q := by
    funext x; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact ((contDiff_det_matrixFun A h).contDiffOn.inv hs).mul (contDiff_adjugate_apply A h p q).contDiffOn
end inv

theorem contDiffOn_matrix_inv_entry₂ (p q : Fin n) : ContDiffOn ℝ ∞ (fun x : Mx n 𝕜 => (Matrix.of x)⁻¹ p q) (U n 𝕜) :=
  contDiffOn_inv_apply (fun x : Mx n 𝕜 => Matrix.of x) (fun i j => contDiff_apply_apply ℝ 𝕜 i j) _ (fun _ hx => hx) p q

def coef (v : Mx n 𝕜) (p : Fin n × Fin n × Bool) (x : Mx n 𝕜) : ℂ :=
  if p.2.2 then ((RCLike.im (((Matrix.of x)⁻¹ * Matrix.of v) p.1 p.2.1) : ℝ) : ℂ) else ((RCLike.re (((Matrix.of x)⁻¹ * Matrix.of v) p.1 p.2.1) : ℝ) : ℂ)

theorem contDiffOn_vectorFieldCoefficient (v : Mx n 𝕜) (p : Fin n × Fin n × Bool) : ContDiffOn ℝ ∞ (coef v p) (U n 𝕜) := by
  have h : ContDiffOn ℝ ∞ (fun x : Mx n 𝕜 => ((Matrix.of x)⁻¹ * Matrix.of v) p.1 p.2.1) (U n 𝕜) := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun i _ => (contDiffOn_matrix_inv_entry₂ _ _).mul contDiffOn_const
  unfold coef
  by_cases hp : p.2.2
  · simp only [hp, if_true]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((RCLike.imCLM (K := 𝕜)).contDiff.comp_contDiffOn h)
  · simp only [hp, Bool.false_eq_true, if_false]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((RCLike.reCLM (K := 𝕜)).contDiff.comp_contDiffOn h)

end GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear
