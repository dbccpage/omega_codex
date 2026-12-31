import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.FourierSeriesOnCube

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Frame
open VolumeStokes
variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {M : Kahler n X}

theorem formInner_smul_right (a b : Ext (E n)) (c : ℂ) : ip a (c • b) = c * ip a b := map_smul (ipL a) c b
theorem formInner_smul_left (a b : Ext (E n)) (c : ℂ) : ip (c • a) b = conj c * ip a b := by rw [← formInner_conj_symm, formInner_smul_right, map_mul, formInner_conj_symm]

theorem indep (T : E n ≃L[ℂ] E n) {w : RealCoordinateIndex n → Cov n} (h : ∀ j v, w j v = co j (T v)) : LinearIndependent ℝ w := by
  refine Fintype.linearIndependent_iff.2 fun g e j => ?_
  have := congr($e (T.symm (realCoordinateEquiv₂ n (Pi.single j 1))))
  simpa [h, co_apply, re_crd_apply, Pi.single_apply, apply_ite] using this

theorem piece (L : M.Local) (O : M.Ops) {μ Q} (V : M.Volume μ) (P : M.Packets Q) {χ : X → ℝ} (hχ : M.Fn (χ ·)) {o a}
    (s : tsupport χ ⊆ (M.chart o).y.source) (q : ∀ x ∈ tsupport χ, (realCoordinateEquiv₂ n).symm ((M.chart o).y x) ∈ cube a) (e : M.Ω) :
    ∃ w : (RealCoordinateIndex n → ℤ) → M.Ω, (∀ b b', HasSum (fun m => M.inn μ b (w m) * M.inn μ (w m) b') (∫ x, (χ x : ℂ) ^ 2 * (ip (b.1 x) (e.1 x) * ip (e.1 x) (b'.1 x)) ∂μ)) ∧
      (∀ c : (RealCoordinateIndex n → ℤ) → ℂ, (∀ r : ℕ, ∃ C, ∀ m, size m ^ r * ‖c m‖ ≤ C) → ∃ u, ∀ b, HasSum (fun m => M.inn μ b (w m) * c m) (M.inn μ b u)) ∧
      ∀ r : ℕ, ∃ C, ∀ m, ∃ b b', ‖M.inn μ b b‖ ≤ C ∧ ‖M.inn μ b' b'‖ ≤ C ∧ (size m : ℂ) ^ r • w m = (Q ^ r) b + b' := by
  have := V.finite
  have s' : tsupport (fun x => (χ x : ℂ)) ⊆ (M.chart o).y.source := by rwa [tsupport_ofReal]
  have mt := (M.chart o).y.open_target.measurableSet
  obtain ⟨g, sg, eg⟩ : ∃ g : E n → ℝ, ContDiffOn ℝ ∞ g (M.chart o).y.target ∧ ∀ t, ((M.chart o).B t).det * g t ^ 2 = 1 :=
    ⟨fun t => (√((M.chart o).B t).det)⁻¹, ((O.density o).1.sqrt fun t _ => ((O.density o).2 t).ne').inv fun t _ => (Real.sqrt_pos.2 ((O.density o).2 t)).ne',
      fun t => by rw [inv_pow, Real.sq_sqrt ((O.density o).2 t).le, mul_inv_cancel₀ ((O.density o).2 t).ne']⟩
  have hψ : M.Fn fun x => (χ x : ℂ) * g ((M.chart o).y x) := fn_cut hχ s' (Complex.ofRealCLM.contDiff.comp_contDiffOn sg)
  set ψ : X → ℂ := fun x => (χ x : ℂ) * g ((M.chart o).y x) with dψ
  have sψ : tsupport ψ ⊆ (M.chart o).y.source := tsupport_mul_subset_left.trans s'
  have mk {F : E n → ℂ} (h : ContDiff ℝ ∞ F) : ∃ u : M.Ω, ∀ x, u.1 x = (ψ x * F ((M.chart o).y x)) • e.1 x :=
    ⟨⟨_, fn_cut hψ sψ h.contDiffOn⟩ * e, fun x => by simp⟩
  choose w hw using fun m => mk (ex_smooth m)
  have ci (b b' : M.Ω) : Continuous fun x => ip (b.1 x) (b'.1 x) := L.cont (O.innerProductMem b b')
  refine ⟨w, fun b b' => ?_, fun c hc => ?_, fun r => ?_⟩
  · let G (b : M.Ω) := (M.chart o).y.target.indicator fun t => ((M.chart o).B t).det • (fun x => ψ x * ip (e.1 x) (b.1 x)) ((M.chart o).y.symm t)
    have hG (b) : Continuous (G b) ∧ HasCompactSupport (G b) := dens O ((L.cont hψ).mul (ci e b)) (tsupport_mul_subset_left.trans sψ)
    have zG (b) : ∀ t ∉ cube a, G b (realCoordinateEquiv₂ n t) = 0 := fun t ht => by
      refine indicator_apply_eq_zero.2 fun h => ?_
      have : χ ((M.chart o).y.symm (realCoordinateEquiv₂ n t)) = 0 := image_eq_zero_of_notMem_tsupport fun k => ht (by simpa [h] using q _ k)
      simp [dψ, this]
    have k (b m) : M.inn μ (w m) b = ∫ v, conj (ex m v) * G b v ∂lebesgueMeasureCoordinates n := by
      rw [Kahler.inn, V.chart o _ (ci _ _), ← integral_indicator mt]
      · congr 1; ext t
        by_cases h : t ∈ (M.chart o).y.target
        · simp only [G, indicator_of_mem h, hw, formInner_smul_left, (M.chart o).y.right_inv h, dψ]; simp; ring
        · simp [G, h]
      · refine Subset.trans (closure_mono ?_) sψ
        refine fun x hx k => hx ?_
        simp only [hw, formInner_smul_left, k]; simp
    have k' (m) : M.inn μ b (w m) = conj (M.inn μ (w m) b) := by simp only [Kahler.inn, ← integral_conj, formInner_conj_symm]
    simp only [k', k]
    convert parseval a (hG b).1 (hG b).2 (zG b) (hG b').1 (hG b').2 (zG b') using 1
    rw [V.chart o _ (((L.cont hχ).fun_pow 2).fun_mul ((ci _ _).fun_mul (ci _ _))), ← integral_indicator mt]
    · congr 1; ext t
      by_cases h : t ∈ (M.chart o).y.target
      · have := congr((($(eg t) : ℝ) : ℂ))
        simp only [G, indicator_of_mem h, (M.chart o).y.right_inv h, dψ, Complex.real_smul, map_mul, formInner_conj_symm, Complex.conj_ofReal]
        push_cast at this
        linear_combination (-((M.chart o).B t).det * (χ ((M.chart o).y.symm t) : ℂ) ^ 2 * (ip (b.1 ((M.chart o).y.symm t)) (e.1 ((M.chart o).y.symm t)) * ip (e.1 ((M.chart o).y.symm t)) (b'.1 ((M.chart o).y.symm t)))) * this
      · simp [G, h]
    · refine Subset.trans (closure_mono ?_) s
      refine fun x hx k => hx ?_
      simp [k]
  · obtain ⟨u, hu⟩ := mk (series_smooth hc)
    refine ⟨u, fun b => ?_⟩
    have i := ((L.cont hψ).fun_mul (ci b e)).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
    have := hasSum_integral_of_summable_integral_norm (μ := μ) (F := fun m x => ip (b.1 x) ((w m).1 x) * c m)
      (fun m => ((ci _ _).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _)
      (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_rapid hc 0).mul_left (∫ x, ‖ψ x * ip (b.1 x) (e.1 x)‖ ∂μ)))
    · simp only [integral_mul_const] at this
      unfold Kahler.inn
      convert this using 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hu, hw, formInner_smul_right, ← tsum_mul_left, ← tsum_mul_right, smul_eq_mul]
      exact tsum_congr fun m => by ring
    · rw [← integral_mul_const]
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i.norm.mul_const _) (.of_forall fun x => ?_)
      simp only [hw, formInner_smul_right, norm_mul, pow_zero, one_mul]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (ex_norm _ _)
  · obtain ⟨θ, a1, b1, -, c1⟩ := bump L isClosed_closure (M.chart o).y.open_source s
    obtain ⟨η, a2, b2, -, c2⟩ := bump L isClosed_closure (M.chart o).y.open_source b1
    have hy (j) : M.Fn fun x => ((η x * re j ((M.chart o).y x) : ℝ) : ℂ) := by
      simpa [co_apply] using fn_cut a2 (o := o) (by rwa [tsupport_ofReal]) (co j).contDiff.contDiffOn
    obtain ⟨C, hC⟩ := P (fun j x => η x * re j ((M.chart o).y x)) (fun x => 1 - θ x) (⟨_, hψ⟩ * e) hy (by simpa using fn_sub (fn_const 1) a1)
      (fun x hx => by
        have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun k => hx (by simp [(c1 x k).self_of_nhds])
        simp [dψ, this])
      (fun x hx => by
        have k : x ∈ tsupport θ := subset_closure (by simp [show θ x = 1 by linarith])
        refine indep ((M.chart o).T x) fun j => df_loc L (hy j) (b1 k) (co j) ?_
        filter_upwards [c2 x k] with z hz
        simp [hz, co_apply]) r
    refine ⟨C * μ.real univ, fun m => ?_⟩
    obtain ⟨b, b', h⟩ := hC m
    refine ⟨b, b', norm_integral_le_of_norm_le_const (.of_forall fun x => (h x).1), norm_integral_le_of_norm_le_const (.of_forall fun x => (h x).2.1), ?_⟩
    ext x
    rw [← (h x).2.2]
    by_cases k : x ∈ tsupport χ
    · have : η x = 1 := (c2 x (subset_closure (by simp [(c1 x k).self_of_nhds]))).self_of_nhds
      simp [hw, this, ex, smul_smul, mul_comm, mul_left_comm]
    · simp [hw, dψ, image_eq_zero_of_notMem_tsupport k]

end GeneralLinearForms.KahlerHodge.Frame
