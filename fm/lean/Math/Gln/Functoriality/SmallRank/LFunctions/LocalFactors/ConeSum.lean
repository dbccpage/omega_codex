import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
section
open Set MeasureTheory Metric
namespace LocalFactorsTheory
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [MeasurableSpace k] [BorelSpace k] {μ : Measure k} [μ.IsAddHaarMeasure] {q : ℝ} {ψ : AddChar k Circle}

structure LF (μ : Measure k) (q : ℝ) (ψ : AddChar k Circle) : Prop where
  hq : 1 < q
  val : ∀ b : k, b ≠ 0 → ∃ j : ℤ, ‖b‖ = q ^ j
  vol : ∀ j : ℤ, μ.real (closedBall 0 (q ^ j)) = q ^ j
  two : ‖(2 : k)‖ = 1
  cont : Continuous ψ
  triv : ∀ b : k, ‖b‖ ≤ 1 → ψ b = 1
  ntriv : ∃ b : k, ‖b‖ = q ∧ ψ b ≠ 1

noncomputable def gg (μ : Measure k) (ψ : AddChar k Circle) (b : k) : ℂ :=
  ∫ x in closedBall (0 : k) 1, (ψ (b * x ^ 2 / 2) : ℂ) ∂μ

omit [IsUltrametricDist k] [ProperSpace k] in
lemma set_shift {S : Set k} (hS : MeasurableSet S) (f : k → ℂ) {y : k} (h : ∀ x, x + y ∈ S ↔ x ∈ S) :
    ∫ x in S, f (x + y) ∂μ = ∫ x in S, f x ∂μ := by
  rw [← integral_indicator hS, ← integral_indicator hS, ← integral_add_right_eq_self (S.indicator f) y]
  congr 1; funext x
  by_cases hx : x ∈ S <;> simp [indicator, hx, h]

omit [ProperSpace k] [MeasurableSpace k] [BorelSpace k] in
lemma ball_shift {r : ℝ} {y : k} (hy : ‖y‖ ≤ r) (x : k) :
    x + y ∈ closedBall (0 : k) r ↔ x ∈ closedBall (0 : k) r := by
  simp only [mem_closedBall_zero_iff]
  refine ⟨fun h => ?_, fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hy)⟩
  have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at this
  exact this.trans (max_le h hy)

omit [IsUltrametricDist k] [ProperSpace k] [BorelSpace k] [μ.IsAddHaarMeasure] in
lemma LF.step (h : LF μ q ψ) {x : k} {j : ℤ} (hx : q ^ j < ‖x‖) : q ^ (j + 1) ≤ ‖x‖ := by
  have q0 := zero_lt_one.trans h.hq
  obtain ⟨i, hi⟩ := h.val x (norm_pos_iff.1 ((zpow_pos q0 j).trans hx))
  rw [hi] at hx ⊢
  exact zpow_le_zpow_right₀ h.hq.le ((zpow_lt_zpow_iff_right₀ h.hq).1 hx)

omit [ProperSpace k] in
lemma LF.orth (h : LF μ q ψ) (c : k) (j : ℤ) :
    ∫ y in closedBall (0 : k) (q ^ j), (ψ (c * y) : ℂ) ∂μ =
      if ‖c‖ ≤ q ^ (-j) then (q : ℂ) ^ j else 0 := by
  have q0 := zero_lt_one.trans h.hq
  have qj := zpow_pos q0 j
  split_ifs with hc
  · rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 1) fun y hy => by
      rw [h.triv]; · simp
      rw [norm_mul, ← inv_mul_cancel₀ qj.ne', ← zpow_neg]
      exact mul_le_mul hc (mem_closedBall_zero_iff.1 hy) (norm_nonneg _) (zpow_pos q0 _).le]
    simp [h.vol]
  · obtain ⟨b, hb, hψ⟩ := h.ntriv
    have h1 := h.step (not_le.1 hc)
    have c0 : 0 < ‖c‖ := (zpow_pos q0 _).trans_le h1
    have hy : ‖b / c‖ ≤ q ^ j := by
      rw [norm_div, div_le_iff₀ c0, hb]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 qj.le)
      rw [← zpow_add₀ q0.ne']; simp
    have := set_shift (μ := μ) measurableSet_closedBall (fun y => (ψ (c * y) : ℂ)) (ball_shift hy)
    simp only [mul_add, mul_div_cancel₀ _ (norm_pos_iff.1 c0), AddChar.map_add_eq_mul, Circle.coe_mul,
      integral_mul_const] at this
    by_contra h0
    exact hψ (Circle.ext (mul_left_cancel₀ h0 (by simpa using this)))

omit [IsUltrametricDist k] in
lemma integral_integral_addChar_swap {S T : Set k} {r r' : ℝ} (hS : S ⊆ closedBall 0 r) (hT : T ⊆ closedBall 0 r')
    (hψ : Continuous ψ) {f : k → k → k} (hf : Continuous f.uncurry) :
    ∫ x in S, ∫ y in T, (ψ (f x y) : ℂ) ∂μ ∂μ = ∫ y in T, ∫ x in S, (ψ (f x y) : ℂ) ∂μ ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.2 ((measure_mono hS).trans_lt measure_closedBall_lt_top).ne
  have : IsFiniteMeasure (μ.restrict T) :=
    isFiniteMeasure_restrict.2 ((measure_mono hT).trans_lt measure_closedBall_lt_top).ne
  refine integral_integral_swap (Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall ?_))
  · exact (continuous_subtype_val.comp (hψ.comp hf)).aestronglyMeasurable
  · intro p; exact (Circle.norm_coe _).le

lemma LF.g_even (h : LF μ q ψ) (j : ℕ) (b : k) (hb : ‖b‖ ≤ q ^ (2 * j))
    (hb' : j = 0 ∨ ‖b‖ = q ^ (2 * j)) : gg μ ψ b = ((q : ℂ) ^ j)⁻¹ := by
  have q0 := zero_lt_one.trans h.hq
  have sub : closedBall (0 : k) (q ^ (-j : ℤ)) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (zpow_le_one_of_nonpos₀ h.hq.le (by omega))
  have small : ∀ y ∈ closedBall (0 : k) (q ^ (-j : ℤ)), ψ (b * y ^ 2 / 2) = 1 := fun y hy => by
    refine h.triv _ ?_
    rw [norm_div, h.two, div_one, norm_mul, norm_pow]
    calc _ ≤ q ^ (2 * j) * (q ^ (-j : ℤ)) ^ 2 := by gcongr; exact mem_closedBall_zero_iff.1 hy
      _ = 1 := by rw [zpow_neg, zpow_natCast, pow_mul']; field_simp
  have cF : Continuous fun x : k => (ψ (b * x ^ 2 / 2) : ℂ) :=
    continuous_subtype_val.comp (h.cont.comp (by fun_prop))
  have iF := cF.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0 : k) 1)
  have d := setIntegral_sdiff measurableSet_closedBall iF sub
  have e1 : ∫ x in closedBall (0 : k) (q ^ (-j : ℤ)), (ψ (b * x ^ 2 / 2) : ℂ) ∂μ = ((q : ℂ) ^ j)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 1) fun y hy => by
      simp [small y hy], setIntegral_const, h.vol]
    simp
  set A := closedBall (0 : k) 1 \ closedBall 0 (q ^ (-j : ℤ))
  have mA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_closedBall
  have e2 : ∫ x in A, (ψ (b * x ^ 2 / 2) : ℂ) ∂μ = 0 := by
    rcases hb' with rfl | hb'
    · simp [A]
    have two : (2 : k) ≠ 0 := norm_ne_zero_iff.1 (by simp [h.two])
    have s := integral_integral_addChar_swap (μ := μ) (S := A) sdiff_subset (subset_refl (closedBall 0 (q ^ (-j : ℤ)))) h.cont
      (f := fun x y => b * (x + y) ^ 2 / 2) (by fun_prop)
    rw [setIntegral_congr_fun mA (g := fun _ => 0) fun x hx => ?_,
      setIntegral_congr_fun measurableSet_closedBall
        (g := fun _ => ∫ x in A, (ψ (b * x ^ 2 / 2) : ℂ) ∂μ) fun y hy => ?_] at s
    · rw [setIntegral_const, setIntegral_const, h.vol, smul_zero] at s
      exact (smul_eq_zero.1 s.symm).resolve_left (zpow_pos q0 _).ne'
    · refine set_shift mA (fun x => (ψ (b * x ^ 2 / 2) : ℂ)) fun x => ?_
      simp only [A, mem_sdiff, ball_shift (mem_closedBall_zero_iff.1 hy),
        ball_shift (mem_closedBall_zero_iff.1 (sub hy))]
    · dsimp only
      rw [setIntegral_congr_fun measurableSet_closedBall
        (g := fun y => (ψ (b * x ^ 2 / 2) : ℂ) * ψ (b * x * y)) fun y hy => ?_,
        integral_const_mul, h.orth, if_neg, mul_zero]
      · have := not_le.1 (mt mem_closedBall_zero_iff.2 hx.2)
        rw [norm_mul, hb', not_le, neg_neg, zpow_natCast]
        refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left this (by positivity))
        rw [zpow_neg, zpow_natCast, pow_mul']; field_simp
      · have : b * (x + y) ^ 2 / 2 = b * x ^ 2 / 2 + b * x * y + b * y ^ 2 / 2 := by field_simp; ring
        simp only [this, AddChar.map_add_eq_mul, small y hy, mul_one, Circle.coe_mul]
  rw [e1, e2] at d
  exact (sub_eq_zero.1 d.symm)

lemma LF.g_ball (h : LF μ q ψ) (j : ℕ) :
    ∫ b in closedBall (0 : k) (q ^ (j : ℤ)), gg μ ψ b ∂μ = (q : ℂ) ^ (j / 2) := by
  have q0 := zero_lt_one.trans h.hq
  have sub : closedBall (0 : k) (q ^ (-((j + 1) / 2 : ℕ) : ℤ)) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (zpow_le_one_of_nonpos₀ h.hq.le (by omega))
  unfold gg
  rw [integral_integral_addChar_swap subset_rfl subset_rfl h.cont (f := fun b x => b * x ^ 2 / 2) (by fun_prop),
    setIntegral_congr_fun measurableSet_closedBall (g := (closedBall (0 : k)
      (q ^ (-((j + 1) / 2 : ℕ) : ℤ))).indicator fun _ => (q : ℂ) ^ j) fun x _ => ?_,
    setIntegral_indicator measurableSet_closedBall, inter_eq_right.2 sub, setIntegral_const, h.vol]
  · have : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
    rw [show (q : ℂ) ^ j = q ^ ((j + 1) / 2) * q ^ (j / 2) by rw [← pow_add]; congr 1; omega]
    simp only [zpow_neg, zpow_natCast, Complex.real_smul]
    push_cast; field_simp
  · have := h.orth (x ^ 2 / 2) j
    simp only [show ∀ b, b * x ^ 2 / 2 = x ^ 2 / 2 * b from fun b => by ring, this]
    simp only [indicator, mem_closedBall_zero_iff, zpow_natCast, norm_div, h.two, div_one, norm_pow]
    refine if_congr ?_ rfl rfl
    rcases eq_or_ne x 0 with rfl | x0
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact iff_of_true (zpow_pos q0 _).le (zpow_pos q0 _).le
    obtain ⟨i, hi⟩ := h.val x x0
    rw [hi, ← zpow_natCast, ← zpow_mul, zpow_le_zpow_iff_right₀ h.hq, zpow_le_zpow_iff_right₀ h.hq]
    omega

end LocalFactorsTheory
end
section
open Set MeasureTheory Metric
namespace LocalFactorsTheory
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [MeasurableSpace k] [BorelSpace k] {μ : Measure k} [μ.IsAddHaarMeasure] {q : ℝ} {ψ : AddChar k Circle}

omit [IsUltrametricDist k] in
lemma LF.g_cont (h : LF μ q ψ) : Continuous (gg μ ψ) :=
  continuous_parametric_integral_of_continuous
    (f := fun b x : k => (ψ (b * x ^ 2 / 2) : ℂ))
    (continuous_subtype_val.comp (h.cont.comp (by fun_prop))) (isCompact_closedBall 0 1)

omit [IsUltrametricDist k] [BorelSpace k] in
lemma LF.g_le (h : LF μ q ψ) (b : k) : ‖gg μ ψ b‖ ≤ 1 := by
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := closedBall (0 : k) 1) (C := 1)
    (f := fun x => (ψ (b * x ^ 2 / 2) : ℂ)) measure_closedBall_lt_top fun x _ => (Circle.norm_coe _).le
  have h0 := h.vol 0
  rw [zpow_zero] at h0
  rwa [h0, mul_one] at this

lemma LF.g_sph (h : LF μ q ψ) (n : ℕ) : ∫ b in sphere (0 : k) (q ^ (n + 1)), gg μ ψ b ∂μ =
    (q : ℂ) ^ ((n + 1) / 2) - (q : ℂ) ^ (n / 2) := by
  have lt : q ^ (n : ℤ) < q ^ ((n + 1 : ℕ) : ℤ) := zpow_lt_zpow_right₀ h.hq (by omega)
  have : sphere (0 : k) (q ^ (n + 1)) =
      closedBall 0 (q ^ ((n + 1 : ℕ) : ℤ)) \ closedBall 0 (q ^ (n : ℤ)) := by
    ext x
    simp only [mem_sphere_zero_iff_norm, mem_sdiff, mem_closedBall_zero_iff, not_le, ← zpow_natCast]
    exact ⟨fun e => ⟨e.le, e ▸ lt⟩, fun e => le_antisymm e.1 (by exact_mod_cast h.step e.2)⟩
  rw [this, setIntegral_sdiff measurableSet_closedBall
    (h.g_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (closedBall_subset_closedBall lt.le), h.g_ball, h.g_ball]

theorem mp2 : MetaplecticLongRootLemma := by
  intro k _ _ _ _ _ μ _ q ψ hq h1 _ h3 h4 h5 h6 h7 g
  have h : LF μ q ψ := ⟨hq, h1, h3, h4, h5, h6, h7⟩
  have q0 := zero_lt_one.trans hq
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have g1 : ∀ b, ‖b‖ ≤ 1 → gg μ ψ b = 1 := fun b hb => by
    simpa using h.g_even 0 b (by simpa) (Or.inl rfl)
  refine ⟨g1, fun j b hb => h.g_even j b hb.le (Or.inr hb), fun j => ?_, fun z hz => ?_⟩
  · have := h.g_sph (2 * j)
    rwa [show (2 * j + 1) / 2 = 2 * j / 2 by omega, sub_self] at this
  set F : k → ℂ := fun b => starRingEnd ℂ (gg μ ψ b) * ((max 1 ‖b‖ : ℝ) : ℂ) ^ (-(z + 1 / 2))
  change Integrable F μ ∧ ∫ b, F b ∂μ = _
  have cF : Continuous F := (Complex.continuous_conj.comp h.g_cont).mul
    (Continuous.cpow (by fun_prop) continuous_const fun b =>
      Complex.ofReal_mem_slitPlane.2 (lt_max_of_lt_left one_pos))
  let S : ℕ → Set k := fun n => sphere 0 (q ^ (n + 1))
  have one : ∀ n : ℕ, 1 < q ^ (n + 1) := fun n => one_lt_pow₀ hq n.succ_ne_zero
  set w : ℂ := (q : ℂ) ^ (-(z + 1 / 2))
  have FS : ∀ n, ∀ b ∈ S n, F b = starRingEnd ℂ (gg μ ψ b) * w ^ (n + 1) := fun n b hb => by
    simp only [F, mem_sphere_zero_iff_norm.1 hb, max_eq_right (one n).le, w]
    rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero qc,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos q0 _).ne'),
      ← Complex.ofReal_log (pow_pos q0 _).le, ← Complex.ofReal_log q0.le, Real.log_pow]
    push_cast; ring_nf
  have iS : ∀ n, IntegrableOn F (S n) μ := fun n =>
    cF.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  have mS : ∀ n, MeasurableSet (S n) := fun n => isClosed_sphere.measurableSet
  have wq : q * ‖w‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_one_add' q0.le (by simp; linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith)
  have iU : IntegrableOn F (⋃ n, S n) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm iS (Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) wq)))
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S n) (C := ‖w‖ ^ (n + 1))
      (f := fun b => ‖F b‖) (isCompact_sphere _ _).measure_lt_top fun b hb => by
        rw [norm_norm, FS n b hb, norm_mul, norm_pow, Complex.norm_conj]
        exact mul_le_of_le_one_left (by positivity) (h.g_le b)
    have h2 : μ.real (S n) ≤ q ^ (n + 1) := by
      have := h3 (n + 1 : ℕ)
      rw [zpow_natCast] at this
      exact this ▸ measureReal_mono sphere_subset_closedBall measure_closedBall_lt_top.ne
    rw [mul_pow, mul_comm]
    exact (le_abs_self _).trans (this.trans (by gcongr))
  have iB : IntegrableOn F (closedBall 0 1) μ :=
    cF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have cpl : (closedBall (0 : k) 1)ᶜ = ⋃ n, S n := by
    ext x
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_iUnion, S, mem_sphere_zero_iff_norm]
    refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => hn ▸ one n⟩
    obtain ⟨i, hi⟩ := h1 x (norm_pos_iff.1 (zero_lt_one.trans hx))
    have := (one_lt_zpow_iff_right₀ hq).1 (hi ▸ hx)
    exact ⟨(i - 1).toNat, by rw [hi, ← zpow_natCast]; congr 1; omega⟩
  have iF : Integrable F μ := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : k) 1), cpl]; exact iB.union iU
  refine ⟨iF, ?_⟩
  have eB : ∫ b in closedBall (0 : k) 1, F b ∂μ = 1 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => 1) fun b hb => by
      simp [F, g1 b (mem_closedBall_zero_iff.1 hb), max_eq_left (mem_closedBall_zero_iff.1 hb)],
      setIntegral_const]
    have := h3 0
    rw [zpow_zero] at this; simp [this]
  have hs := hasSum_integral_iUnion mS (fun a b hab => Set.disjoint_left.2 fun x ha hb => hab (by
    have := (mem_sphere_zero_iff_norm.1 ha).symm.trans (mem_sphere_zero_iff_norm.1 hb)
    simpa using pow_right_injective₀ q0 hq.ne' this)) iU
  have eS : ∀ n, ∫ b in S n, F b ∂μ = ((q : ℂ) ^ ((n + 1) / 2) - (q : ℂ) ^ (n / 2)) * w ^ (n + 1) :=
    fun n => by
      rw [setIntegral_congr_fun (mS n) (FS n), integral_mul_const, integral_conj, h.g_sph]; simp
  set X : ℂ := (q : ℂ) ^ (-(2 * z))
  have hX : q * w ^ 2 = X := by
    rw [← Complex.cpow_nat_mul, show X = (q : ℂ) ^ (1 + ((2 : ℕ) : ℂ) * (-(z + 1 / 2))) by
      simp only [X]; congr 1; push_cast; ring, Complex.cpow_add _ _ qc, Complex.cpow_one]
  have nX : ‖X‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith)
  have hs2 : HasSum (fun n => ∫ b in S n, F b ∂μ) (0 + (1 - (q : ℂ)⁻¹) * X * (1 - X)⁻¹) := by
    refine HasSum.even_add_odd ?_ ?_
    · simp [eS, show ∀ m, (2 * m + 1) / 2 = m from fun m => by omega]
    · refine (funext fun m => ?_ : (fun m => ∫ b in S (2 * m + 1), F b ∂μ) = _) ▸
        (hasSum_geometric_of_norm_lt_one nX).mul_left ((1 - (q : ℂ)⁻¹) * X)
      rw [eS, show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, ← hX]
      field_simp; ring
  have X1 : 1 - X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at nX; simp at nX
  rw [← integral_add_compl measurableSet_closedBall iF, eB, cpl, hs.unique hs2, div_inv_eq_mul,
    neg_add, Complex.cpow_add _ _ qc, Complex.cpow_neg_one]
  change _ = (1 - X)⁻¹ * (1 - (q : ℂ)⁻¹ * X)
  field_simp; ring

end LocalFactorsTheory
end
section
open Set Polynomial
namespace LocalFactorsTheory

lemma pow_bd {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (U : A) {B M : ℝ} (hB : 0 ≤ B)
    (hM : 1 ≤ M) (L : List ℂ) : (∀ l ∈ L, ‖l‖ ≤ B ∧ ‖U - algebraMap ℂ A l‖ ≤ M * B) → ∀ V : A,
    V * (L.map fun l => U - algebraMap ℂ A l).prod = 0 → ∀ a : ℕ,
    ‖V * U ^ a‖ ≤ ‖V‖ * M ^ L.length * (1 + a) ^ L.length * B ^ a := by
  induction L with
  | nil => intro _ V h a; simp at h; simp [h]
  | cons l L ih =>
    intro hl V h a
    obtain ⟨h1, h2⟩ := hl l (by simp)
    have ih' := ih (fun l' h' => hl l' (by simp [h'])) (V * (U - algebraMap ℂ A l))
      (by simpa [mul_assoc] using h)
    have hM0 : 0 ≤ M := by linarith
    simp only [List.length_cons]
    set k := L.length
    induction a with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, one_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hM)
    | succ a iha =>
      have e : V * U ^ (a + 1) = V * (U - algebraMap ℂ A l) * U ^ a + l • (V * U ^ a) := by
        rw [Algebra.algebraMap_eq_smul_one, pow_succ']; simp [mul_sub, sub_mul, mul_assoc]
      have n1 : ‖V * (U - algebraMap ℂ A l)‖ ≤ ‖V‖ * (M * B) :=
        (norm_mul_le _ _).trans (by gcongr)
      have n2 : ((1 : ℝ) + a) ^ k ≤ (1 + (a + 1 : ℕ)) ^ k := by gcongr; omega
      rw [e]
      calc _ ≤ ‖V‖ * (M * B) * M ^ k * (1 + a) ^ k * B ^ a +
            B * (‖V‖ * M ^ (k + 1) * (1 + a) ^ (k + 1) * B ^ a) := by
            refine (norm_add_le _ _).trans (add_le_add ((ih' a).trans (by gcongr)) ?_)
            rw [norm_smul]; gcongr
        _ = ‖V‖ * M ^ (k + 1) * ((1 + a) ^ k * (1 + (a + 1 : ℕ))) * B ^ (a + 1) := by
            push_cast; ring
        _ ≤ _ := by rw [pow_succ ((1 : ℝ) + _)]; gcongr

open scoped Matrix.Norms.Operator in
theorem matBound : MatBound := by
  intro n D C b hb
  set M : ℝ := 1 + D * |C| / b
  refine ⟨(M ^ D) ^ n, D * n, fun U B hU hB hs a j k => ?_⟩
  have : Nonempty (Fin D) := ⟨j⟩
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have B0 : ∀ i, 0 ≤ B i := fun i => hb.le.trans (hB i).1
  have ent : ∀ V : Matrix (Fin D) (Fin D) ℂ, ‖V j k‖ ≤ ‖V‖ := fun V => by
    have : ‖V j k‖₊ ≤ ‖V‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact (Finset.single_le_sum (f := fun k => ‖V j k‖₊) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans (Finset.le_sup (f := fun i => ∑ j, ‖V i j‖₊) (Finset.mem_univ j))
    exact_mod_cast this
  have nU : ∀ i, ‖U i‖ ≤ D * |C| := fun i => by
    have : ‖U i‖₊ ≤ ⟨D * |C|, by positivity⟩ := by
      rw [Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun j _ => ?_
      refine NNReal.coe_le_coe.1 ?_
      rw [NNReal.coe_sum]
      change _ ≤ D * |C|
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun k => ‖U i j k‖) |C|
        fun k _ => (hU i j k).trans (le_abs_self _)
    exact_mod_cast this
  have one : ∀ i, ‖U i ^ a i‖ ≤ M ^ D * (1 + ∑ i, (a i : ℝ)) ^ D * B i ^ a i := fun i => by
    have hc := (IsAlgClosed.splits (U i).charpoly).eq_prod_roots_of_monic (U i).charpoly_monic
    have len : (U i).charpoly.roots.toList.length = D := by
      rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; simp
    have := pow_bd (U i) (B0 i) hM (U i).charpoly.roots.toList (fun l hl => by
      have h1 : ‖l‖ ≤ B i := by
        by_cases h0 : l = 0
        · simpa [h0] using B0 i
        · exact hs i l (Matrix.mem_spectrum_iff_isRoot_charpoly.2
            (isRoot_of_mem_roots (Multiset.mem_toList.1 hl))) h0
      refine ⟨h1, (norm_sub_le _ _).trans ?_⟩
      rw [norm_algebraMap']
      have : D * |C| / b * b ≤ D * |C| / b * B i := by gcongr; exact (hB i).1
      rw [div_mul_cancel₀ _ hb.ne'] at this
      simp only [M]; linarith [nU i]) 1 (by
        have h0 := Matrix.aeval_self_charpoly (U i)
        rw [hc, ← Multiset.coe_toList (U i).charpoly.roots, Multiset.map_coe, Multiset.prod_coe,
          map_list_prod, List.map_map] at h0
        rw [one_mul, ← h0]; congr 2; funext l; simp) (a i)
    rw [one_mul, norm_one, one_mul, len] at this
    refine this.trans ?_
    have := B0 i
    gcongr
    exact Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)
  refine (ent _).trans ((List.norm_prod_le _).trans ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => one i).trans (le_of_eq ?_)
  simp [Finset.prod_mul_distrib, pow_mul, mul_pow]

lemma summable_pi' {v : ℤ → ℝ} (hv : Summable v) (h0 : ∀ k, 0 ≤ v k) (N : ℕ) :
    Summable fun μ : Fin N → ℤ => ∏ i, v (μ i) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    refine (Fin.consEquiv fun _ => ℤ).summable_iff.1 ?_
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using
      hv.mul_of_nonneg ih h0 fun μ => Finset.prod_nonneg fun i _ => h0 _

lemma one_add_sum_le {ι : Type} (S : Finset ι) (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 + x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have := Finset.sum_nonneg fun j (_ : j ∈ S) => h j
    nlinarith [h i]

theorem coneSum : ConeSum := by
  intro n E c q η Y hq hη
  have q0 : 0 < q := by linarith
  set m : ℝ := (n + 1) * |(c : ℝ)|
  let v : ℤ → ℝ := fun k => q ^ (m * (Y + η)) * ((1 + |(k : ℝ)|) ^ E * (q ^ (-η)) ^ |(k : ℝ)|)
  have sn : Summable fun k : ℕ => (1 + (k : ℝ)) ^ E * (q ^ (-η)) ^ (k : ℝ) := by
    have r0 : 0 < q ^ (-η) := by positivity
    have := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one E (r := q ^ (-η))
      (by rw [Real.norm_eq_abs, abs_of_pos r0]; exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))
    refine (this.mul_right (q ^ (-η))⁻¹).congr fun k => ?_
    rw [Real.rpow_natCast]; push_cast; field_simp; ring
  have sv : Summable v := Summable.mul_left _ (Summable.of_nat_of_neg (by simpa using sn) (by simpa using sn))
  refine ⟨_, summable_pi' sv (fun k => by positivity) (n + 1), fun μ h1 h2 y hy π => ?_⟩
  have low : ∀ i : Fin (n + 1), -(((n : ℝ) + 1 - i) * |(c : ℝ)|) ≤ μ i := fun i => by
    have := le_abs_self (c : ℝ)
    induction i using Fin.reverseInduction with
    | last => have : (-c : ℝ) ≤ μ (Fin.last n) := by exact_mod_cast h2
              simp; linarith
    | cast i ih =>
      have : (μ i.succ - c : ℝ) ≤ μ i.castSucc := by exact_mod_cast h1 i
      simp at ih ⊢; linarith
  have low' : ∀ i, -m ≤ μ i := fun i => by
    have := low i; have : 0 ≤ (i : ℝ) * |(c : ℝ)| := by positivity
    simp only [m]; linarith
  have m0 : 0 ≤ m := by positivity
  calc _ ≤ (∏ i, (q ^ (-μ i : ℝ)) ^ y (π i)) * (∏ i, (1 + |(μ i : ℝ)|)) ^ E := by
        gcongr; exact one_add_sum_le _ _ fun _ => abs_nonneg _
    _ = ∏ i, ((q ^ (-μ i : ℝ)) ^ y (π i) * (1 + |(μ i : ℝ)|) ^ E) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        simp only [v]
        rw [mul_left_comm, mul_comm, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
        gcongr
        · exact hq.le
        obtain ⟨a1, a2⟩ := hy (π i)
        have := low' i
        rcases le_total 0 (μ i : ℝ) with h | h
        · rw [abs_of_nonneg h]; nlinarith [mul_nonneg m0 (show 0 ≤ Y + η by linarith)]
        · rw [abs_of_nonpos h]; nlinarith [mul_nonneg m0 (show 0 ≤ Y - y (π i) by linarith)]

end LocalFactorsTheory
end
