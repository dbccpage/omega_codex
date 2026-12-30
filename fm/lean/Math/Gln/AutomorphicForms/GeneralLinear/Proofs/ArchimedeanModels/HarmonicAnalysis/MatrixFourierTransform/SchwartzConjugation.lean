import Mathlib

open Filter MeasureTheory Set Complex
open scoped Topology SchwartzMap LineDeriv

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierDeterminantOperator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (m : Measure E) [m.IsAddHaarMeasure]

def ee (l : E →L[ℝ] ℝ) (x : E) : ℂ := exp (I * (l x : ℝ))

theorem norm_expCharacter (l : E →L[ℝ] ℝ) (x : E) : ‖ee l x‖ = 1 := by
  unfold ee; rw [mul_comm]; exact norm_exp_ofReal_mul_I _

theorem hasFDerivAt_ee (l : E →L[ℝ] ℝ) (x : E) : HasFDerivAt (ee l) ((ee l x * I) • (ofRealCLM.comp l)) x := by
  have h1 : HasFDerivAt (fun x : E => I * ((l x : ℝ) : ℂ)) (I • (ofRealCLM.comp l)) x :=
    ((ofRealCLM.comp l).hasFDerivAt).const_mul I
  have h2 := h1.cexp
  rw [smul_smul] at h2
  exact h2

theorem continuous_expCharacter (l : E →L[ℝ] ℝ) : Continuous (ee l) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_ee l x).continuousAt

theorem int_e (l : E →L[ℝ] ℝ) (Θ : 𝓢(E, ℂ)) : Integrable (fun x => Θ x * ee l x) m := by
  refine (Θ.integrable (μ := m)).norm.mono' ((Θ.integrable (μ := m)).aestronglyMeasurable.mul (continuous_expCharacter l).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_expCharacter, mul_one]

theorem ibp (l : E →L[ℝ] ℝ) (Θ : 𝓢(E, ℂ)) (v : E) :
    ∫ x, (∂_{v} Θ) x * ee l x ∂m = -(I * (l v : ℝ)) * ∫ x, Θ x * ee l x ∂m := by
  have fd : ∀ x, fderiv ℝ (ee l) x v = (I * (l v : ℝ)) * ee l x := by
    intro x
    rw [(hasFDerivAt_ee l x).fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := m) (f := ee l) (g := Θ) (v := v)
    (by
      refine ((int_e m l Θ).const_mul (I * (l v : ℝ))).congr (Eventually.of_forall fun x => ?_)
      show _ = fderiv ℝ (ee l) x v * Θ x
      rw [fd]; ring)
    (by
      refine (int_e m l (∂_{v} Θ)).congr (Eventually.of_forall fun x => ?_)
      show (∂_{v} Θ) x * ee l x = ee l x * fderiv ℝ Θ x v
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; ring)
    (by
      refine (int_e m l Θ).congr (Eventually.of_forall fun x => ?_)
      show Θ x * ee l x = ee l x * Θ x
      ring)
    (fun x _ => (hasFDerivAt_ee l x).differentiableAt) (fun x _ => Θ.differentiableAt)
  calc ∫ x, (∂_{v} Θ) x * ee l x ∂m = ∫ x, ee l x * fderiv ℝ Θ x v ∂m :=
        integral_congr_ae (Eventually.of_forall fun x => by
          show (∂_{v} Θ) x * ee l x = ee l x * fderiv ℝ Θ x v
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; ring)
    _ = -∫ x, fderiv ℝ (ee l) x v * Θ x ∂m := h
    _ = _ := by
        rw [neg_mul, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show fderiv ℝ (ee l) x v * Θ x = _
        rw [fd]; ring

theorem tsupport_subset_of_eq_zero {Θ Θ' : E → ℂ} (h : ∀ x, x ∉ tsupport Θ → Θ' x = 0) : tsupport Θ' ⊆ tsupport Θ :=
  closure_minimal (fun x hx => by by_contra hn; exact hx (h x hn)) (isClosed_tsupport _)

theorem lineDeriv_eq_zero_of_notMem_tsupport (Θ : 𝓢(E, ℂ)) (v : E) (x : E) (hx : x ∉ tsupport Θ) : (∂_{v} Θ) x = 0 := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_of_notMem_tsupport ℝ hx]; rfl

def cj (Θ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap Θ

theorem schwartzConj_apply (Θ : 𝓢(E, ℂ)) (x : E) : cj Θ x = (starRingEnd ℂ) (Θ x) := rfl

theorem tsupport_cj_subset (Θ : 𝓢(E, ℂ)) : tsupport (cj Θ) ⊆ tsupport Θ :=
  tsupport_subset_of_eq_zero fun x hx => by rw [schwartzConj_apply, image_eq_zero_of_notMem_tsupport hx, map_zero]

end GeneralLinearForms.Proofs₂.FourierDeterminantOperator
