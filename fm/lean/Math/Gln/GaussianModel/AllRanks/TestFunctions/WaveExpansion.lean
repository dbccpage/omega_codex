import Gln.GaussianModel.AllRanks.TestFunctions.PartitionOfUnity
import Gln.GaussianModel.AllRanks.TestFunctions.Series

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

abbrev WaveIndex (ι : Type) := (ι → ℚ) × (ι → ℚ)

open WaveIndex

variable {ι κ E F : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {j : WaveIndex ι}

namespace WaveIndex

def part (j : WaveIndex ι) (f : κ → ι) : WaveIndex κ := (j.1 ∘ f, j.2 ∘ f)

def Fits (j : WaveIndex ι) (N : ℕ) : Prop := ratToFinite j.1 ∈ lattice ι (N : ℚ)⁻¹ ∧ ratToFinite j.2 ∈ lattice ι (N : ℚ)⁻¹

def size (j : WaveIndex ι) : ℝ := (1 + ‖real (rat j.1)‖) * (1 + ‖real (rat j.2)‖)

def weight (j : WaveIndex ι) : ℝ := (ratHeight j.1 * ratHeight j.2) ^ 4

theorem one_le_size (j : WaveIndex ι) : 1 ≤ j.size := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
theorem one_le_weight (j : WaveIndex ι) : 1 ≤ j.weight := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_ratHeight _) (one_le_ratHeight _))

variable (ι) in
theorem summable_weight : Summable fun j : WaveIndex ι => j.weight⁻¹ := by
  simpa only [weight, mul_pow, mul_inv] using (summable_ratHeight ι).mul_of_nonneg (summable_ratHeight ι) (fun _ => by positivity) fun _ => by positivity

theorem Fits.weight_le (h : j.Fits N) (n : N ≠ 0) : j.weight ≤ (N ^ 2 * j.size) ^ (Fintype.card ι * 4) := by
  have := ratHeight_pos j.1
  have := ratHeight_pos j.2
  grw [weight, ratHeight_le n h.1, ratHeight_le n h.2, ← mul_pow, ← pow_mul, mul_mul_mul_comm, sq, size]

theorem exists_fits (j : WaveIndex ι) : ∃ N ≠ 0, j.Fits N ∧ N * j.size ≤ j.weight := by
  have (t : ι → ℚ) : (∏ i, (t i).den : ℕ) * (1 + ‖real (rat t)‖) ≤ ratHeight t := by
    grw [ratHeight, Finset.prod_mul_distrib, Nat.cast_prod, norm_le_sum_abs]
    refine mul_le_mul_of_nonneg_left (show 1 + ∑ i, |(t i : ℝ)| ≤ _ from ?_) (by positivity)
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a s n h => grw [Finset.sum_cons, Finset.prod_cons, ← h]; linarith [show 0 ≤ |(t a : ℝ)| * ∑ c ∈ s, |(t c : ℝ)| by positivity]
  have n : (∏ i, (j.1 i).den) * ∏ i, (j.2 i).den ≠ 0 := by positivity
  refine ⟨_, n, ⟨(ratToFinite_mem_lattice_inv_iff_den_dvd n).2 fun i => (Finset.dvd_prod_of_mem (j.1 · |>.den) (by simp)).mul_right _,
    (ratToFinite_mem_lattice_inv_iff_den_dvd n).2 fun i => (Finset.dvd_prod_of_mem (j.2 · |>.den) (by simp)).mul_left _⟩, ?_⟩
  rw [Nat.cast_mul, size, mul_mul_mul_comm]
  exact (mul_le_mul (this _) (this _) (by positivity) (ratHeight_pos _).le).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_ratHeight _) (one_le_ratHeight _)) (by simp))

end WaveIndex

theorem exists_modulatedWindow (j : WaveIndex ι) : ∃ φ : Test ι ℝ, (∀ x, φ x = ripple j.2 x * window (x - centre j.1)) ∧ (∀ N, j.Fits N → φ.level ∣ N) ∧
    ∀ k, φ.seminorm k ≤ 2 ^ Fintype.card ι * 14 ^ k * (window : Test ι ℝ).seminorm k * j.size ^ k := by
  classical
  refine ⟨map Complex.reCLM (∑ s, amp s • modulate (-rat (signed s j.2)) (map Complex.ofRealCLM (translate (centre j.1) window))), fun x => ?_, fun N h => ?_, fun k => ?_⟩
  · refine .trans (congrArg Complex.re ?_) (Complex.ofReal_re _)
    simp [ripple_eq, Finset.sum_mul, mul_assoc]
  · exact (level_map_dvd ..).trans <| level_sum_dvd fun s _ => (level_smul_dvd ..).trans <|
      level_modulate_dvd ((level_map_dvd ..).trans (level_translate_dvd (by simp [window]) h.1)) (by simpa [signed_mem] using h.2)
  · have c : ‖real (centre j.1)‖ ≤ ‖real (rat j.1)‖ := by
      rw [show real (rat j.1) = (2 : ℝ) • real (centre j.1) by ext; simp [centre]; ring, norm_smul]; simp [two_mul]
    have := (window : Test ι ℝ).seminorm_nonneg k
    grw [seminorm_map_le, Complex.reCLM_norm, one_mul, seminorm_sum_le]
    trans ∑ _ : ι → Bool, (14 * (1 + ‖real (rat j.2)‖)) ^ k * ((1 + ‖real (rat j.1)‖) ^ k * (window : Test ι ℝ).seminorm k)
    · refine Finset.sum_le_sum fun s _ => (seminorm_smul ..).trans_le ((mul_le_of_le_one_left (seminorm_nonneg ..) (norm_amp_le_one s)).trans ?_)
      grw [seminorm_modulate_le, map_neg, norm_neg, norm_signed, seminorm_map_le, Complex.ofRealCLM_norm, one_mul, seminorm_translate_le, c]
    · exact le_of_eq (by simp [size, mul_pow]; ring)

def modulatedWindow (j : WaveIndex ι) : Test ι ℝ := (exists_modulatedWindow j).choose

theorem modulatedWindow_apply (j : WaveIndex ι) (x) : modulatedWindow j x = ripple j.2 x * window (x - centre j.1) := (exists_modulatedWindow j).choose_spec.1 x
theorem WaveIndex.Fits.level_dvd (h : j.Fits N) : (modulatedWindow j).level ∣ N := (exists_modulatedWindow j).choose_spec.2.1 N h

omit [Fintype ι] [Fintype κ] in
theorem WaveIndex.Fits.part (h : j.Fits N) (f : κ → ι) : (j.part f).Fits N := ⟨fun i => h.1 (f i), fun i => h.2 (f i)⟩

theorem mem_Zhat_and_abs_lt_of_wave_ne_zero {x} (h : modulatedWindow j x ≠ 0) (i) : (x i).2 - algebraMap ℚ 𝔸f (j.1 i) ∈ Zhat ∧ |(x i).1 - j.1 i / 2| < 2⁻¹ :=
  of_window (x := x - centre j.1) (right_ne_zero_of_mul ((modulatedWindow_apply j x).symm.trans_ne h)) i

theorem wave_eq_columns (j : WaveIndex (ι × κ)) : modulatedWindow j = columns fun c => modulatedWindow (j.part (·, c)) := by
  ext; simp only [columns_apply, modulatedWindow_apply, window_apply, ripple, Fintype.prod_prod_type_right, Finset.prod_mul_distrib]; rfl

theorem wave_eq_tensor_inl_inr (j : WaveIndex (ι ⊕ κ)) : modulatedWindow j = (modulatedWindow (j.part Sum.inl)).tensor (modulatedWindow (j.part Sum.inr)) := by
  ext; simp only [tensor_apply, modulatedWindow_apply, window_apply, ripple, Fintype.prod_sum_type]; exact mul_mul_mul_comm ..

variable (ι) in
theorem seminorm_wave_le_size_pow (k : ℕ) : ∃ C > 0, ∀ j : WaveIndex ι, (modulatedWindow j).seminorm k ≤ C * j.size ^ k :=
  ⟨max _ 1, by simp, fun j => ((exists_modulatedWindow j).choose_spec.2.2 k).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans j.one_le_size) k))⟩

variable (ι) in
theorem gauge_wave_le_weight_pow (k : ℕ) : ∃ C > 0, ∀ j : WaveIndex ι, (modulatedWindow j).gauge k ≤ C * j.weight ^ k := by
  obtain ⟨C, p, h⟩ := seminorm_wave_le_size_pow ι k
  refine ⟨C, p, fun j => ?_⟩
  obtain ⟨N, n, f, l⟩ := j.exists_fits
  have := j.one_le_size
  grw [gauge_le f.level_dvd n (h j), mul_left_comm, ← mul_pow, l]

def coeff (j : WaveIndex ι) : Test ι E →ₗ[ℝ] E := ⟨⟨fun φ => ∫ x, modulatedWindow j x • φ x,
  fun φ ψ => by simpa using integral_add ((modulatedWindow j).mul φ).integrable ((modulatedWindow j).mul ψ).integrable⟩, fun c φ => by simp [← integral_smul, smul_comm c]⟩

theorem coeff_apply (j) (φ : Test ι E) : coeff j φ = ∫ x, modulatedWindow j x • φ x := rfl

theorem coeff_smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (j) (c : 𝕜) (φ : Test ι E) : coeff j (c • φ) = c • coeff j φ := by
  simp [coeff_apply, ← integral_smul, smul_comm _ c]

theorem exists_of_coeff {φ : Test ι E} (h : coeff j φ ≠ 0) : ∃ x, modulatedWindow j x ≠ 0 ∧ φ x ≠ 0 := by simpa using exists_ne_zero_of_integral_ne_zero h

theorem seminorm_window_mul {φ : Test ι E} {c : ι → 𝔸} {l : ℕ} {B : ℝ}
    (h : ∀ r ≤ l, ∀ y (u : Euc ι), (∀ i, |u i - (c i).1| ≤ 2⁻¹) → ‖iteratedFDeriv ℝ r (φ.slice y) u‖ ≤ B) :
    (window.mul (translate (-c) φ)).seminorm l ≤ 2 ^ l * (window : Test ι ℝ).seminorm l * B := Decays.le fun y => by
  classical
  have b : Schwartz.Bound l (fun u : Euc ι => if ∀ i, |u i - (c i).1| ≤ 2⁻¹ then B else φ.seminorm l) (φ.slice (y + finite c)) :=
    ⟨SchwartzMap.smooth _ ⊤, fun r a u => by split_ifs with m; exacts [h r a _ u m, (φ.decays l _).bound.le r a u]⟩
  have := (norm_nonneg _).trans (h 0 l.zero_le 0 (real c) (by simp))
  have := (window : Test ι ℝ).seminorm_nonneg l
  simp only [mul_apply, translate_apply, sub_neg_eq_add]
  refine (Schwartz.Bound.smul (window.decays l y) (b.shift (real c))).decays_on (by positivity) fun u m => le_of_eq ?_
  have (i : ι) : |u i| ≤ 2⁻¹ := closure_minimal (t := {u : Euc ι | |u i| ≤ 2⁻¹}) (fun u n => (of_window (x := vec u y) (left_ne_zero_of_smul n) i).2.le) (isClosed_le (by fun_prop) continuous_const) m
  rw [ite_eq_left (by simpa)]; field_simp

variable [CompleteSpace E]

theorem coeff_map [CompleteSpace F] (j) (L : E →L[ℝ] F) (φ : Test ι E) : coeff j (map L φ) = L (coeff j φ) := by
  simpa [coeff_apply] using L.integral_comp_comm ((modulatedWindow j).mul φ).integrable

def WaveIndex.piece (L : E →L[ℝ] ℝ) (φ : Test ι E) (a : ι → ℚ) : Test ι ℂ := map Complex.ofRealCLM (map L (window.mul (translate (-centre a) φ)))

theorem coeff_eq_piece (L : E →L[ℝ] ℝ) (φ : Test ι E) (j : WaveIndex ι) : (L (coeff j φ) : ℂ) = ∫ y, ripple j.2 y * translate (centre j.1) (piece L φ j.1) y := by
  rw [← coeff_map, coeff_apply, ← integral_complex_ofReal]; simp [piece, modulatedWindow_apply, mul_assoc]

theorem norm_coeff_le_piece [DecidableEq ι] (L : E →L[ℝ] ℝ) (φ : Test ι E) (j : WaveIndex ι) : ‖L (coeff j φ)‖ ≤ ∑ s, ‖transform (piece L φ j.1) (rat (signed s j.2))‖ := by
  rw [← Complex.norm_real, coeff_eq_piece, integral_ripple, transform_translate]
  exact norm_sum_le_of_le _ fun s _ => by grw [norm_mul, norm_amp_le_one]; simp [Circle.norm_coe]

theorem fits_and_level {φ : Test ι E} (h : coeff j φ ≠ 0) : j.Fits φ.level ∧ ∀ L, (piece L φ j.1).level ∣ φ.level := by
  classical
  obtain ⟨x, a, b⟩ := exists_of_coeff h
  have m : ratToFinite j.1 ∈ lattice ι (φ.level : ℚ)⁻¹ := by
    simpa using sub_mem (φ.hasLevel.support b) (one_le_lattice φ.level_ne_zero ((mem_lattice_one (y := finite x - ratToFinite j.1)).2 (mem_Zhat_and_abs_lt_of_wave_ne_zero a · |>.1)))
  have d (L : E →L[ℝ] ℝ) : (piece L φ j.1).level ∣ φ.level :=
    (level_map_dvd ..).trans ((level_map_dvd ..).trans (level_mul_dvd (by simp [window]) (level_translate_dvd dvd_rfl (neg_mem m))))
  refine ⟨⟨m, by_contra fun n => h (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L => ?_)⟩, d⟩
  exact norm_le_zero_iff.1 <| (norm_coeff_le_piece L φ j).trans_eq <| Finset.sum_eq_zero fun s _ => norm_eq_zero.2 <| by_contra fun z =>
    n (signed_mem.1 (((hasLevel _).mono ((level_transform_dvd _).trans (d L)) φ.level_ne_zero).support z))

theorem fits_of_coeff {φ : Test ι E} (h : coeff j φ ≠ 0) : j.Fits φ.level := (fits_and_level h).1

variable (ι E) in
theorem coeff_local (k : ℕ) : ∃ l, ∃ C > 0, ∀ (φ : Test ι E) (j : WaveIndex ι) (B : ℝ),
    (∀ r ≤ l, ∀ y (u : Euc ι), (∀ i, |u i - j.1 i / 2| ≤ 2⁻¹) → ‖iteratedFDeriv ℝ r (φ.slice y) u‖ ≤ B) →
    (1 + ‖real (rat j.2)‖) ^ k * ‖coeff j φ‖ ≤ C * ((φ.level : ℝ) ^ Fintype.card ι * B) := by
  classical
  obtain ⟨l, C, p, h⟩ := seminorm_transform_le ι ℂ k
  obtain ⟨W, q, w⟩ : ∃ W > 0, 2 ^ l * (window : Test ι ℝ).seminorm l ≤ W := ⟨max _ 1, by simp, le_max_left ..⟩
  refine ⟨l, 2 ^ Fintype.card ι * C * W, by positivity, fun φ j B b => ?_⟩
  have := (norm_nonneg _).trans (b 0 l.zero_le 0 (real (centre j.1)) (by simp [centre]))
  obtain z | n := eq_or_ne (coeff j φ) 0
  · rw [z, norm_zero, mul_zero]; positivity
  obtain ⟨L, o, e⟩ := exists_dual_vector'' ℝ (coeff j φ)
  have s : (piece L φ j.1).seminorm l ≤ W * B := by
    grw [piece, seminorm_map_le, Complex.ofRealCLM_norm, one_mul, seminorm_map_le, seminorm_window_mul (c := centre j.1) b, w, o, one_mul]
  have t (m : ι → Bool) := (((transform (piece L φ j.1)).le_seminorm k (rat (signed m j.2))).trans (h _)).trans
    (show _ ≤ C * ((φ.level : ℝ) ^ Fintype.card ι * (W * B)) by grw [s, Nat.le_of_dvd φ.level_pos ((fits_and_level n).2 L)])
  simp only [norm_signed] at t
  grw [show ‖coeff j φ‖ = ‖L (coeff j φ)‖ by simp [e], norm_coeff_le_piece, Finset.mul_sum, Finset.sum_le_sum fun m _ => t m]
  exact le_of_eq (by simp; ring)

variable (ι E) in
theorem coeff_decay (k : ℕ) : ∃ l, ∃ C > 0, ∀ (φ : Test ι E) (j : WaveIndex ι), j.size ^ k * ‖coeff j φ‖ ≤ C * ((φ.level : ℝ) ^ Fintype.card ι * φ.seminorm l) := by
  obtain ⟨l, C, p, h⟩ := coeff_local ι E k
  refine ⟨l + k, C * (2 + Fintype.card ι) ^ k, by positivity, fun φ j => ?_⟩
  grw [size, mul_pow, mul_assoc, h φ j ((2 + Fintype.card ι) ^ k * φ.seminorm (l + k) / (1 + ‖real (rat j.1)‖) ^ k)]
  · exact le_of_eq (by field_simp)
  intro r a y u b
  have c : ‖(2 : ℝ) • u - real (rat j.1)‖ ≤ ∑ _ : ι, 1 := (norm_le_sum_abs _).trans <| Finset.sum_le_sum fun i _ => by
    have := abs_le.1 (b i)
    change |2 * u i - (j.1 i : ℝ)| ≤ 1
    exact abs_le.2 (by constructor <;> linarith)
  have d : 1 + ‖real (rat j.1)‖ ≤ (2 + Fintype.card ι) * (1 + ‖u‖) := by
    have := norm_le_norm_add_norm_sub ((2 : ℝ) • u) (real (rat j.1))
    simp [norm_smul] at this c
    linarith [show 0 ≤ Fintype.card ι * ‖u‖ by positivity]
  grw [le_div_iff₀' (by positivity), d, mul_pow, mul_assoc, ← φ.size_le_seminorm _ y, ← Schwartz.le_size _ (a.trans (l.le_add_right k)) u]
  gcongr <;> simp

variable (ι E) in
theorem coeff_le_weight (k : ℕ) : ∃ l, ∃ C > 0, ∀ (φ : Test ι E) (j : WaveIndex ι),
    j.size ^ k * ‖coeff j φ‖ ≤ C * ((φ.level : ℝ) ^ (9 * Fintype.card ι) * φ.seminorm l) * j.weight⁻¹ := by
  obtain ⟨l, C, p, h⟩ := coeff_decay ι E (k + Fintype.card ι * 4)
  refine ⟨l, C, p, fun φ j => (le_mul_inv_iff₀ (one_pos.trans_le j.one_le_weight)).2 ?_⟩
  have := φ.seminorm_nonneg l
  have := j.one_le_size
  obtain z | n := eq_or_ne (coeff j φ) 0
  · rw [z, norm_zero, mul_zero, zero_mul]; positivity
  · grw [(fits_of_coeff n).weight_le φ.level_ne_zero]
    linear_combination (φ.level : ℝ) ^ (8 * Fintype.card ι) * h φ j

variable (ι E) in
theorem coeff_le (a : ℕ) : ∃ k, ∃ C > 0, ∀ (φ : Test ι E) (j : WaveIndex ι), j.weight ^ a * ‖coeff j φ‖ ≤ C * φ.gauge k := by
  obtain ⟨l, C, p, h⟩ := coeff_decay ι E (Fintype.card ι * 4 * a)
  refine ⟨(8 * a + 1) * Fintype.card ι + l, C, p, fun φ j => ?_⟩
  have := j.one_le_weight
  obtain z | n := eq_or_ne (coeff j φ) 0
  · simp [z, p, φ.gauge_nonneg]
  · grw [(fits_of_coeff n).weight_le φ.level_ne_zero, ← φ.le_gauge (Nat.le_add_right _ l) (Nat.le_add_left l _)]
    linear_combination (φ.level : ℝ) ^ (8 * a * Fintype.card ι) * h φ j

theorem summable_coeff (φ : Test ι E) (k : ℕ) : Summable fun j : WaveIndex ι => j.size ^ k * ‖coeff j φ‖ :=
  have ⟨_, _, _, h⟩ := coeff_le_weight ι E k
  ((summable_weight ι).mul_left _).of_nonneg_of_le (fun j => by have := j.one_le_size; positivity) (h φ)

variable (ι E) in
theorem tsum_coeff_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test ι E, ∑' j : WaveIndex ι, j.size ^ k * ‖coeff j φ‖ ≤ C * ((φ.level : ℝ) ^ (9 * Fintype.card ι) * φ.seminorm l) := by
  obtain ⟨l, C, p, h⟩ := coeff_le_weight ι E k
  have q (j : WaveIndex ι) := inv_pos.2 (one_pos.trans_le j.one_le_weight)
  exact ⟨l, C * ∑' j : WaveIndex ι, j.weight⁻¹, mul_pos p ((summable_weight ι).tsum_pos (q · |>.le) 0 (q 0)),
    fun φ => (hasSum_le (h φ) (φ.summable_coeff k).hasSum ((summable_weight ι).hasSum.mul_left _)).trans_eq (mul_right_comm ..)⟩

def smulRight (φ : Test ι ℝ) (e : E) : Test ι E := map (.toSpanSingleton ℝ e) φ

omit [CompleteSpace E] in
@[simp] theorem smulRight_apply (φ : Test ι ℝ) (e : E) (x) : φ.smulRight e x = φ x • e := rfl

omit [CompleteSpace E] in
theorem seminorm_smulRight_le (φ : Test ι ℝ) (e : E) (k) : (φ.smulRight e).seminorm k ≤ φ.seminorm k * ‖e‖ :=
  (seminorm_map_le ..).trans (by rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm])

theorem sums_wave_smulRight_coeff (φ : Test ι E) : Sums (fun j => (modulatedWindow j).smulRight (coeff j φ)) φ.level φ := by
  have s (k : ℕ) : Summable fun j => ((modulatedWindow j).smulRight (coeff j φ)).seminorm k := by
    obtain ⟨C, -, h⟩ := seminorm_wave_le_size_pow ι k
    exact ((φ.summable_coeff k).mul_left C).of_nonneg_of_le (fun _ => seminorm_nonneg ..) fun j => by grw [seminorm_smulRight_le, h, mul_assoc]
  refine ⟨φ.level_ne_zero, fun j => ?_, s, fun x => ?_⟩
  · obtain z | n := eq_or_ne (coeff j φ) 0
    · rw [show (modulatedWindow j).smulRight (coeff j φ) = 0 by ext; simp [z]]; simp
    · exact (level_map_dvd ..).trans (fits_of_coeff n).level_dvd
  obtain ⟨v, h⟩ := (s 0).of_norm_bounded (f := fun j => (modulatedWindow j).smulRight (coeff j φ) x) fun j => norm_le_seminorm _ 0 x
  suffices v = φ x from this ▸ h
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L => ((h.mapL L).prod_fiberwise fun a => ?_).unique (one_mul (L (φ x)) ▸ (hasSum_window x).mul_right (L (φ x)))
  obtain z | n := eq_or_ne (window (x - centre a)) 0
  · simp [modulatedWindow_apply, z]
  have := (hasSum_ripple (translate (centre a) (piece L φ a)) (x := x) fun t m => by
    simp [piece, add_sub_assoc, not_not.1 (mt (eq_zero_of_window n) m)]).mul_left (window (x - centre a) : ℂ)
  simp only [← fun m => coeff_eq_piece L φ (a, m)] at this
  rw [← Complex.hasSum_ofReal]
  convert this using 2 <;> simp [piece, modulatedWindow_apply] <;> ring

theorem sums_real (φ : Test ι ℝ) : Sums (fun j => coeff j φ • modulatedWindow j) φ.level φ := by
  convert φ.sums_wave_smulRight_coeff using 2; ext; exact mul_comm ..

theorem sums_complex (φ : Test ι ℂ) : Sums (fun j => coeff j φ • toComplex (modulatedWindow j)) φ.level φ := by
  convert φ.sums_wave_smulRight_coeff using 2; ext; simp [mul_comm]

theorem hasSum_modulatedWindow (T : Test ι ℝ →ₗ[ℝ] F) {φ : Test ι ℝ} (b : BoundedAt T φ.level) : HasSum (fun j => coeff j φ • T (modulatedWindow j)) (T φ) := by
  simpa using φ.sums_real.apply b

end Grand.Test
