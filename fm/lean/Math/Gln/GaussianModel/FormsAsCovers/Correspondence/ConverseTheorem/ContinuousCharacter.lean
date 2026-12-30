import Mathlib

namespace FormsAsCovers.Close.Converse

open Filter Topology MeasureTheory
open Complex (I exp)
open scoped NNReal ENNReal

variable {X ι : Type} [MeasurableSpace X] [Countable ι] {μ : Measure X} {C : ℝ≥0}

theorem exists_frequency {H : AddSubgroup (ℝ × (X → ℝ))} (near : ∀ a ∈ H, eLpNorm (fun x => exp (a.2 x * I) - 1) 2 μ ≤ C * ‖a.1‖ₑ)
    {a : ι → ℝ × (X → ℝ)} (mem : ∀ i, a i ∈ H) {i₀} (ne : (a i₀).1 ≠ 0) : ∀ᵐ x ∂μ, ∃ t : ℝ, ∀ i, exp ((a i).2 x * I) = exp (t * (a i).1 * I) := by
  have step (n : ℕ) : ∃ γ ∈ H, γ.1 ≠ 0 ∧ ∀ i, ∃ m : ℤ, ‖(a i).1 - m * γ.1‖ ≤ 2⁻¹ ^ n := by
    obtain dense | ⟨g, e⟩ := (H.map (.fst _ _)).dense_or_cyclic
    · obtain ⟨_, ⟨γ, m, rfl⟩, p, l⟩ := dense.exists_between (x := 0) (y := 2⁻¹ ^ n) (by positivity)
      exact ⟨γ, m, p.ne', fun i => ⟨_, (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ p)).trans_le ((Int.sub_floor_div_mul_lt _ p).trans l).le⟩⟩
    obtain ⟨γ, m, rfl⟩ := e.ge (AddSubgroup.subset_closure rfl)
    choose c e using fun i => AddSubgroup.mem_closure_singleton.1 (e.le ⟨_, mem i, rfl⟩)
    simp only [AddMonoidHom.coe_fst, zsmul_eq_mul] at e
    exact ⟨γ, m, right_ne_zero_of_mul ((e i₀).trans_ne ne), fun i => ⟨c i, by simp [e]⟩⟩
  choose γ into ne m le using step
  have small i := summable_norm_of_tsum_eLpNorm_ne_top (μ := μ) (f := fun n x => exp ((a i - m n i • γ n).2 x * I) - 1) one_le_two <| by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => near _ (sub_mem (mem i) (zsmul_mem (into n) _)))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (tsum_enorm_ne_top_iff_summable_norm.2 <| .of_nonneg_of_le (by simp) (fun n => by simpa using le n i)
      (show Summable fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ by simpa using summable_geometric_two))
  filter_upwards [ae_all_iff.2 small, ae_bdd_liminf_atTop_of_eLpNorm_bdd (μ := μ) (R := C) (f := fun n => (γ n).1⁻¹ • fun x => exp ((γ n).2 x * I) - 1)
    two_ne_zero fun n => by grw [eLpNorm_const_smul, near _ (into n), mul_left_comm, ← enorm_mul, inv_mul_cancel₀ (ne n)]; simp] with x small bounded
  obtain ⟨B, lt, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 bounded
  obtain ⟨t, -, φ, mono, lim⟩ := (isCompact_closedBall 0 (Real.pi / 2 * B)).tendsto_subseq' (x := fun n => (γ n).1⁻¹ * (exp ((γ n).2 x * I)).arg) <|
    (frequently_lt_of_liminf_lt (h := lt)).mono fun n l => by
      grw [mem_closedBall_zero_iff, ← show ‖_‖ ≤ (B : ℝ) from enorm_le_coe.1 l.le, Pi.smul_apply, norm_smul, norm_mul, mul_left_comm, Real.norm_eq_abs (Complex.arg _),
        ← Complex.angle_one_right (Complex.exp_ne_zero _), Complex.angle_le_mul_norm_sub (by simp) (by simp)]
  refine ⟨t, fun i => ?_⟩
  have near : Tendsto (fun n => m n i * (γ n).1) atTop (𝓝 (a i).1) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (by simp) (fun n => (norm_sub_rev ..).trans_le (le n i)) (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num))
  have := ((tendsto_iff_norm_sub_tendsto_zero.2 (small i).tendsto_atTop_zero).comp mono.tendsto_atTop).mul
    ((lim.ofReal.mul (near.comp mono.tendsto_atTop).ofReal).mul_const I).cexp
  refine (tendsto_nhds_unique tendsto_const_nhds (this.congr fun n => ?_)).trans (one_mul _)
  have e := congr($(Complex.norm_mul_exp_arg_mul_I (exp ((γ (φ n)).2 x * I))) ^ m (φ n) i)
  have ne := Complex.ofReal_ne_zero.2 (ne (φ n))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul] at e
  refine (congrArg (_ * ·) (.trans (congrArg exp ?_) e)).trans ?_
  · simp only [Function.comp]; push_cast; field_simp
  · simp [← Complex.exp_add]; ring_nf

theorem ae_exists_eq_exp {ℓ : ι → ℝ} {u : ι → X → ℂ} {A : ℝ≥0∞} (meas : ∀ i, Measurable (u i)) (fin : A ≠ ⊤) {i₀} (ne : ℓ i₀ ≠ 0)
    (size : ∀ m : Multiset ι, eLpNorm (m.map u).prod 2 μ = A)
    (near : ∀ m n : Multiset ι, eLpNorm ((m.map u).prod - (n.map u).prod) 2 μ ≤ C * ‖(m.map ℓ).sum - (n.map ℓ).sum‖ₑ) :
    ∀ᵐ x ∂μ, ∃ t : ℝ, ∀ i, u i x = exp (t * ℓ i * I) := by
  have unit i : ∀ᵐ x ∂μ, u i x = exp ((u i x).arg * I) := by
    have := meas i
    have e (j : ℕ) : ∫⁻ x, .ofReal (‖u i x ^ j‖ ^ 2) ∂μ = A ^ 2 := by
      simpa [← size (.replicate j i)] using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := u i ^ j) two_ne_zero (this.pow_const j).aestronglyMeasurable).symm
    have s : ∫⁻ x, .ofReal ((‖u i x‖ ^ 2 - 1) ^ 2) + (.ofReal (‖u i x ^ 1‖ ^ 2) + .ofReal (‖u i x ^ 1‖ ^ 2)) ∂μ =
        0 + ∫⁻ x, .ofReal (‖u i x ^ 2‖ ^ 2) + .ofReal (‖u i x ^ 0‖ ^ 2) ∂μ := by
      simp (disch := positivity) only [← ENNReal.ofReal_add, zero_add, norm_pow]
      congr! 3; ring
    simp (disch := fun_prop) only [lintegral_add_left, e] at s
    filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 ((ENNReal.add_left_inj (by finiteness)).1 s)] with x e
    have : ‖u i x‖ = 1 := by nlinarith [(sq_nonpos_iff _).1 (ENNReal.ofReal_eq_zero.1 e), norm_nonneg (u i x)]
    simpa [this] using (Complex.norm_mul_exp_arg_mul_I (u i x)).symm
  have prod (m : Multiset ι) : Measurable (m.map u).prod ∧ ∀ᵐ x ∂μ, ‖(m.map u).prod x‖ = 1 := by
    induction m using Multiset.induction with
    | empty => exact ⟨measurable_const, by simp⟩
    | cons i m h =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨(meas i).mul h.1, by filter_upwards [unit i, h.2] with x a b; rw [Pi.mul_apply, norm_mul, b, a, Complex.norm_exp_ofReal_mul_I, one_mul]⟩
  refine ((exists_frequency (C := C) (a := fun i => (ℓ i, fun x => (u i x).arg)) (H := .closure _) (fun a m => ?_)
    (fun i => AddSubgroup.subset_closure (Set.mem_range_self i)) ne).and (ae_all_iff.2 unit)).mono fun x ⟨⟨t, h⟩, e⟩ => ⟨t, fun i => (e i).trans (h i)⟩
  obtain ⟨m, n, e, h⟩ : ∃ m n : Multiset ι, a.1 = (m.map ℓ).sum - (n.map ℓ).sum ∧ ∀ᵐ x ∂μ, (m.map u).prod x = exp (a.2 x * I) * (n.map u).prod x := by
    induction m using AddSubgroup.closure_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨{i}, 0, by simp, by simpa using unit i⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add a b _ _ h k =>
      obtain ⟨⟨m, n, e, h⟩, m', n', f, k⟩ := And.intro h k
      refine ⟨m + m', n + n', by simp [e, f]; ring, ?_⟩
      filter_upwards [h, k] with x h k
      simp only [Multiset.map_add, Multiset.prod_add, Pi.mul_apply, h, k, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    | neg a _ h =>
      obtain ⟨m, n, e, h⟩ := h
      exact ⟨n, m, by simp [e], h.mono fun x h => by rw [h]; simp [Complex.exp_neg]⟩
  have meas := (prod m).1.sub (prod n).1
  rw [e, eLpNorm_congr_ae (g := ((m.map u).prod - (n.map u).prod) / (n.map u).prod)]
  · exact (eLpNorm_congr_norm_ae (meas.div (prod n).1).aestronglyMeasurable meas.aestronglyMeasurable ((prod n).2.mono fun x e =>
      (norm_div ..).trans (by rw [e, div_one]))).trans_le (near m n)
  filter_upwards [h, (prod n).2] with x h e
  exact eq_div_of_mul_eq (norm_ne_zero_iff.1 (e.trans_ne one_ne_zero)) (by rw [Pi.sub_apply, h]; ring)

theorem exists_shift_le (ν : Measure ℝ) [ν.IsAddRightInvariant] [IsFiniteMeasureOnCompacts ν] {b : ℝ → ℂ} (smooth : ContDiff ℝ 1 b)
    (c : HasCompactSupport b) : ∃ C : ℝ≥0, ∀ r s, eLpNorm (fun y => b (y - r) - b (y - s)) 2 ν ≤ C * ‖r - s‖ₑ := by
  obtain ⟨K, lip⟩ := smooth.lipschitzWith_of_hasCompactSupport c one_ne_zero
  have cont := smooth.continuous
  have fin := c.measure_ne_top (μ := ν)
  refine ⟨((ν (tsupport b) + ν (tsupport b)) ^ (2⁻¹ : ℝ)).toNNReal * K, fun r s => ?_⟩
  rw [← eLpNorm_restrict_eq_of_support_subset (s := (· + -r) ⁻¹' tsupport b ∪ (· + -s) ⁻¹' tsupport b) (by fun_prop)
    (Function.support_subset_iff'.2 fun y n => by
      simp only [sub_eq_add_neg y]
      rw [image_eq_zero_of_notMem_tsupport (f := b) (not_or.1 n).1, image_eq_zero_of_notMem_tsupport (f := b) (not_or.1 n).2, sub_self])]
  refine (eLpNorm_le_of_ae_bound (C := K * ‖r - s‖) (by fun_prop) (.of_forall fun y => by simpa [abs_sub_comm] using lip.norm_sub_le (y - r) (y - s))).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (by finiteness), ENNReal.ofReal_mul K.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal, mul_assoc,
    Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  grw [measure_union_le, measure_preimage_add_right, measure_preimage_add_right]

end FormsAsCovers.Close.Converse
