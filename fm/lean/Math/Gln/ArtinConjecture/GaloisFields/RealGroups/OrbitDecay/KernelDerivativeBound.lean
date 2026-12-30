import Mathlib.Analysis.Calculus.ParametricIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}

def pd (K : E × X → ℂ) (x : X) (Y : E) (m : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ :=
  (iteratedFDeriv ℝ m K (Y, x)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E X)

def ser (μ : Measure X) (K : E × X → ℂ) (f : X → ℂ) (Y : E) : FormalMultilinearSeries ℝ E ℂ :=
  fun m => ∫ x, f x • pd K x Y m ∂μ

theorem continuous_pd {K : E × X → ℂ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) (Y : E) (m : ℕ) :
    Continuous fun x => pd K x Y m :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m => ContinuousLinearMap.inl ℝ E X)).continuous.comp
    ((hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp (continuous_const.prodMk continuous_id))

theorem norm_partialDeriv_le_iteratedFDeriv (K : E × X → ℂ) (x : X) (Y : E) (m : ℕ) :
    ‖pd K x Y m‖ ≤ ‖iteratedFDeriv ℝ m K (Y, x)‖ := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.inl ℝ E X‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [Prod.norm_def])
  have h2 : ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ E X‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h1)
  calc _ ≤ ‖iteratedFDeriv ℝ m K (Y, x)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_one _

theorem hasFDerivAt_pd {K : E × X → ℂ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) (x : X) (Y : E) (m : ℕ) :
    HasFDerivAt (fun Y => pd K x Y m) ((pd K x Y (m + 1)).curryLeft) Y := by
  have h1 := hK.ftaylorSeries.fderiv m (by exact_mod_cast ENat.natCast_lt_top m) (Y, x)
  have h2 := h1.comp Y (hasFDerivAt_prodMk_left (𝕜 := ℝ) Y x)
  have h3 := (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m => ContinuousLinearMap.inl ℝ E X)).hasFDerivAt.comp Y h2
  refine h3.congr_fderiv ?_
  ext v w
  simp only [pd, ftaylorSeries, ContinuousMultilinearMap.curryLeft_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp


theorem clm_int_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : X → E →L[ℝ] G) (b : X → ℝ) (hb : Integrable b μ) (hφ : AEStronglyMeasurable φ μ)
    (hle : ∀ x, ‖φ x‖ ≤ b x) (v : E) :
    (∫ x, φ x ∂μ) v = ∫ x, φ x v ∂μ ∧ Integrable (fun x => φ x v) μ :=
  ⟨ContinuousLinearMap.integral_apply (hb.mono' hφ (ae_of_all _ hle)) v,
    (hb.mono' hφ (ae_of_all _ hle)).apply_continuousLinearMap v⟩

theorem hasFTaylorSeriesUpTo_integral_kernel {K : E × X → ℂ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (hb : ∀ m : ℕ, ∃ M, ∀ p, ‖iteratedFDeriv ℝ m K p‖ ≤ M) {f : X → ℂ} (hf : Integrable f μ) :
    HasFTaylorSeriesUpTo ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => ∫ x, K (Y, x) * f x ∂μ) (ser μ K f) := by
  have meas : ∀ Y m, AEStronglyMeasurable (fun x => f x • pd K x Y m) μ := fun Y m =>
    hf.aestronglyMeasurable.smul (continuous_pd hK Y m).aestronglyMeasurable
  have intg : ∀ Y m, Integrable (fun x => f x • pd K x Y m) μ := fun Y m => by
    obtain ⟨M, hM⟩ := hb m
    refine (hf.norm.mul_const M).mono' (meas Y m) (ae_of_all _ fun x => ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left ((norm_partialDeriv_le_iteratedFDeriv _ _ _ _).trans (hM _)) (norm_nonneg _)
  have hd : ∀ m : ℕ, ∀ Y, HasFDerivAt (fun y => ser μ K f y m) (ser μ K f Y m.succ).curryLeft Y := by
    intro m Y
    obtain ⟨M, hM⟩ := hb (m + 1)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℂ ≃ₗᵢ[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ
    have mF' : ∀ y, AEStronglyMeasurable (fun x => L (f x • pd K x y (m + 1))) μ := fun y =>
      L.continuous.comp_aestronglyMeasurable (meas y (m + 1))
    have bd : ∀ y x, ‖L (f x • pd K x y (m + 1))‖ ≤ ‖f x‖ * M := fun y x => by
      rw [LinearIsometryEquiv.norm_map, norm_smul]
      exact mul_le_mul_of_nonneg_left ((norm_partialDeriv_le_iteratedFDeriv _ _ _ _).trans (hM _)) (norm_nonneg _)
    have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (x₀ := Y) (s := Set.univ)
      (F := fun y x => f x • pd K x y m)
      (F' := fun y x => L (f x • pd K x y (m + 1)))
      (bound := fun x => ‖f x‖ * M) Filter.univ_mem (Eventually.of_forall fun y => meas y m) (intg Y m)
      (mF' Y) (ae_of_all _ fun x y _ => bd y x) (hf.norm.mul_const M)
      (ae_of_all _ fun x y _ => by
        refine ((hasFDerivAt_pd hK x y m).const_smul (f x)).congr_fderiv ?_
        ext v w; simp [L])
    refine key.congr_fderiv ?_
    ext v w
    obtain ⟨e1, e2⟩ := clm_int_apply (fun x => L (f x • pd K x Y (m + 1))) _ (hf.norm.mul_const M) (mF' Y)
      (bd Y) v
    rw [e1, ContinuousMultilinearMap.integral_apply e2]
    simp only [ser, ContinuousMultilinearMap.curryLeft_apply]
    rw [ContinuousMultilinearMap.integral_apply (intg Y (m + 1))]
    simp [L]
  refine ⟨fun Y => ?_, fun m _ Y => hd m Y,
    fun m _ => continuous_iff_continuousAt.2 fun Y => (hd m Y).continuousAt⟩
  show (∫ x, f x • pd K x Y 0 ∂μ) 0 = _
  rw [ContinuousMultilinearMap.integral_apply (intg Y 0)]
  congr 1; ext x
  simp [pd, mul_comm]

theorem deriv_bound {K : E × X → ℂ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (hb : ∀ m : ℕ, ∃ M, ∀ p, ‖iteratedFDeriv ℝ m K p‖ ≤ M) {f : X → ℂ} (hf : Integrable f μ)
    (n : ℕ) (M : ℝ) (hM : ∀ p, ‖iteratedFDeriv ℝ n K p‖ ≤ M) (Y : E) :
    ‖iteratedFDeriv ℝ n (fun Y => ∫ x, K (Y, x) * f x ∂μ) Y‖ ≤ M * ∫ x, ‖f x‖ ∂μ := by
  rw [← (hasFTaylorSeriesUpTo_integral_kernel hK hb hf).eq_iteratedFDeriv (by exact_mod_cast le_top) Y]
  refine (norm_integral_le_of_norm_le (hf.norm.mul_const M) (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left ((norm_partialDeriv_le_iteratedFDeriv _ _ _ _).trans (hM _)) (norm_nonneg _)
  · rw [integral_mul_const, mul_comm]

end ArtinGaloisProofs.SmoothKernelIntegral
