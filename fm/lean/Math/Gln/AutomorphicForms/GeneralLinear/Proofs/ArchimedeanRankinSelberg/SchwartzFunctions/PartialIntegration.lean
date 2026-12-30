import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open MeasureTheory Filter
open scoped SchwartzMap Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzFibreIntegration

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bd (X : 𝓢(E × F, V)) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e f, ‖e‖ ^ k * ‖X (e, f)‖ ≤ C * (1 + ‖f‖) ^ (-(N : ℝ)) := by
  refine ⟨2 ^ (k + N) * (Finset.Iic (k + N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) X,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun e f => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + N, 0)) (k := k + N) (n := 0)
    le_rfl le_rfl X (e, f)
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : ‖e‖ ≤ 1 + ‖(e, f)‖ := (norm_fst_le (e, f)).trans (by linarith)
  have h2 : 1 + ‖f‖ ≤ 1 + ‖(e, f)‖ := by have := norm_snd_le (e, f); simpa using this
  have hp : 0 < 1 + ‖f‖ := by positivity
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖e‖ ^ k * ‖X (e, f)‖ * (1 + ‖f‖) ^ N = (‖e‖ ^ k * (1 + ‖f‖) ^ N) * ‖X (e, f)‖ := by ring
    _ ≤ ((1 + ‖(e, f)‖) ^ k * (1 + ‖(e, f)‖) ^ N) * ‖X (e, f)‖ := by gcongr
    _ = (1 + ‖(e, f)‖) ^ (k + N) * ‖X (e, f)‖ := by rw [pow_add]
    _ ≤ _ := h

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]

theorem wi : Integrable (fun f : F => (1 + ‖f‖) ^ (-((Module.finrank ℝ F + 1 : ℕ) : ℝ))) ν :=
  integrable_one_add_norm (by push_cast; linarith)

theorem meas (X : 𝓢(E × F, V)) (e : E) : AEStronglyMeasurable (fun f => X (e, f)) ν :=
  (X.continuous.comp (by fun_prop : Continuous fun f : F => (e, f))).aestronglyMeasurable

theorem intg (X : 𝓢(E × F, V)) (e : E) : Integrable (fun f => X (e, f)) ν := by
  obtain ⟨C, _, h⟩ := bd X 0 (Module.finrank ℝ F + 1)
  exact ((wi ν).const_mul C).mono' (meas ν X e) (Eventually.of_forall fun f => by simpa using h e f)

def D (X : 𝓢(E × F, V)) : 𝓢(E × F, E →L[ℝ] V) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ)
    ((ContinuousLinearMap.compL ℝ E (E × F) V).flip (ContinuousLinearMap.inl ℝ E F))
    (SchwartzMap.fderivCLM ℝ (E × F) V X)

def I (X : 𝓢(E × F, V)) (e : E) : V := ∫ f, X (e, f) ∂ν

theorem hasFDerivAt_partialIntegral [CompleteSpace V] (X : 𝓢(E × F, V)) (e : E) : HasFDerivAt (I ν X) (I ν (D X) e) e := by
  obtain ⟨C, _, h⟩ := bd (D X) 0 (Module.finrank ℝ F + 1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (F := fun e f => X (e, f))
    (F' := fun e f => D X (e, f)) univ_mem (Eventually.of_forall fun e => meas ν X e) (intg ν X e)
    (meas ν (D X) e) (Eventually.of_forall fun f e _ => by simpa using h e f) ((wi ν).const_mul C)
    (Eventually.of_forall fun f e _ => ?_)
  exact (X.hasFDerivAt (e, f)).comp e (hasFDerivAt_prodMk_left e f)

theorem key (n : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (X : 𝓢(E × F, V)), ContDiff ℝ n (I ν X) ∧
      ∀ k : ℕ, ∃ C, ∀ e, ‖e‖ ^ k * ‖iteratedFDeriv ℝ n (I ν X) e‖ ≤ C := by
  induction n with
  | zero =>
    intro V _ _ _ X
    refine ⟨?_, fun k => ?_⟩
    · exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun e => (hasFDerivAt_partialIntegral ν X e).continuousAt)
    · obtain ⟨C, _, h⟩ := bd X k (Module.finrank ℝ F + 1)
      refine ⟨C * ∫ f : F, (1 + ‖f‖) ^ (-((Module.finrank ℝ F + 1 : ℕ) : ℝ)) ∂ν, fun e => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      calc ‖e‖ ^ k * ‖I ν X e‖ ≤ ‖e‖ ^ k * ∫ f, ‖X (e, f)‖ ∂ν := by
            gcongr; exact norm_integral_le_integral_norm _
        _ = ∫ f, ‖e‖ ^ k * ‖X (e, f)‖ ∂ν := (integral_const_mul _ _).symm
        _ ≤ ∫ f, C * (1 + ‖f‖) ^ (-((Module.finrank ℝ F + 1 : ℕ) : ℝ)) ∂ν :=
            integral_mono ((intg ν X e).norm.const_mul _) ((wi ν).const_mul C) (fun f => h e f)
        _ = _ := integral_const_mul _ _
  | succ n ih =>
    intro V _ _ _ X
    have hf : fderiv ℝ (I ν X) = I ν (D X) := funext fun e => (hasFDerivAt_partialIntegral ν X e).fderiv
    obtain ⟨h1, h2⟩ := ih (E →L[ℝ] V) (D X)
    refine ⟨?_, fun k => ?_⟩
    · have : ContDiff ℝ ((n : ℕ∞ω) + 1) (I ν X) :=
        contDiff_succ_iff_fderiv.2 ⟨fun e => (hasFDerivAt_partialIntegral ν X e).differentiableAt, by simp, hf ▸ h1⟩
      exact_mod_cast this
    · obtain ⟨C, h⟩ := h2 k
      exact ⟨C, fun e => by rw [← norm_iteratedFDeriv_fderiv, hf]; exact h e⟩

theorem main : GeneralLinearForms.ArchimedeanRankinSelberg.SchwartzPartialIntegral := by
  intro E F _ _ _ _ _ _ _ _ ν _ X
  exact ⟨intg ν X, ⟨I ν X, contDiff_infty.2 fun n => (key ν n ℂ X).1, fun k n => (key ν n ℂ X).2 k⟩,
    fun e => rfl⟩

end GeneralLinearForms.Proofs₂.SchwartzFibreIntegration
