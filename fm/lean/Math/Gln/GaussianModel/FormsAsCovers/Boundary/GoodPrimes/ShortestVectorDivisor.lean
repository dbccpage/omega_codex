import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.TailBound
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Defs
import Gln.GaussianModel.AllRanks.EntryTimes.Divisors
import Gln.GaussianModel.AllRanks.Limit.DivisorNorms

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Real Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} (U : HasUnits c) {N : Window}
include U

theorem exists_gauged_majorant : ∃ k, ∃ C > 0, ∀ p, Gauged (c p) k (C * majorant p) := by
  obtain ⟨k, C, h⟩ := U.bound
  refine ⟨k, max C 1, by positivity, fun p => ?_⟩
  have := majorant_pos p
  refine ⟨by positivity, fun φ => ?_⟩
  have := φ.gauge_nonneg k
  grw [h, ← le_max_left C 1, mul_left_comm, mul_assoc]

theorem estimates : ∃ C, ∀ p, Estimates (c p) C (majorant p) :=
  have ⟨k, C, h⟩ := U.bound
  (eventually_estimates n k C).exists.imp fun _ E p => E _ _ (majorant_pos p) (h · p)

theorem units_mirror : HasUnits fun p => (c p).mirror := by
  obtain ⟨k, C, _, g⟩ := exists_gauged_majorant U
  obtain ⟨l, K, _, h⟩ := Test.gauge_mirror_le (Fin n) k
  refine ⟨fun φ => by simpa only [Chain.mirror_G] using U.unit _, l, K * C, fun φ p => ?_⟩
  have := majorant_pos p
  grw [Chain.mirror_G, (g p).le, h]
  exact le_of_eq (by ring)

theorem concave_least (δ) {K} (hK : IsCompact K) : IsConvex fun p => -least (c p) N 1 δ K := by
  refine (IsConvex.sSup (f := fun x p => -entry (c p) N 1 δ x) (fun x _ => .of_unit ?_) ?_ hK).congr fun p => ?_
  · simpa [entry_one] using U.unit (-gap (round _ δ) N.mod (N.point x))
  swap
  · rw [least, ← Real.sSup_neg, ← image_neg_eq_neg, image_image]
  obtain ⟨k, C, _, g⟩ := exists_gauged_majorant U
  rintro ⟨u, a⟩ - ε hε
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  rw [nhds_prod_eq, nhds_discrete (N.Cell n), prod_pure, eventually_map]
  set φ := bump (round _ δ) N.mod (vec u (N.lift a))
  have : Tendsto (fun u' => (φ.level : ℝ) ^ k * ((1 + ‖u' - u‖) ^ (k + 1) * φ.seminorm (k + 1) * ‖u' - u‖) * C) (𝓝 u) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually_le_const hε] with u' h p
  have := majorant_pos p
  grw [← h, ← Test.gauge_le (Test.level_sub_dvd (Test.level_translate_dvd dvd_rfl (zero_mem _)) dvd_rfl) φ.level_ne_zero
    (seminorm_translate_sub_le φ k (u' - u)), mul_assoc, ← (g p).le]
  simp [φ, ← bump_add, ← vec_add, gap_eq, entry_one, Window.point]

theorem domLE_least (six : 6 ∣ N.size) : ∃ k : ℕ, ∀ {δ w r : ℝ}, 0 < δ → δ ≤ 1 → 12 * δ ≤ w → r⁻¹ ≤ w → 2 * w ≤ r → 2 ≤ r → N.size ≤ r → log (r / δ) ≤ r →
    DominatedSizeLE (fun p => least (c p) N 1 δ (shell n N w)) (r ^ k) := by
  obtain ⟨C, E⟩ := estimates U
  obtain ⟨k, h₁, h₂⟩ := ((eventually_le_pow fun r => r ^ C + C + (r + C + 2) * C).and (eventually_le_pow fun r => (r * r) ^ C + C * C + C * (1 + r))).exists
  refine ⟨k, fun {δ w r} hδ one narrow a b two size log => ?_⟩
  refine ((concave_least U δ (isCompact_shell w)).dominatedSizeLE_of_sizeLE fun p => ?_).neg.congr fun _ => neg_neg _
  obtain ⟨A⟩ : Nonempty (Atoms (c p) N) := inferInstance
  have pos := majorant_pos p
  have z := (c p).z_nonneg
  have hw : 0 < w := by linarith
  rw [norm_neg]
  refine abs_le.2 ⟨?_, ?_⟩
  · have l₁ : -(r ^ C * majorant p) - C * majorant p ≤ -(r ^ C * majorant p) := sub_le_self _ (by positivity)
    have l₂ : -(r ^ C * majorant p) - C * majorant p ≤ -(C * majorant p) := by linarith [show 0 ≤ r ^ C * majorant p by positivity]
    have early := (A.le_stop (w := r) (by positivity)).2 ⟨fun _ m => (c p).isLowerSet_times _ ((le_of_lt m).trans l₁) ((E p).early_times two size),
      by linarith [spread_mono (c p) l₂, (E p).early_spread], fun a ne near => l₁.trans ((E p).le_time A two size ne (by simpa using near.2))⟩
    have := (E p).le_least A one_ne_zero hδ narrow
    rw [fibreWeight_one] at this
    grw [← h₁ r two]
    linarith [le_cap_stop A hδ (show δ ≤ 2 * w by linarith) b le_rfl, mul_le_mul_of_nonneg_left log z,
      mul_le_mul_of_nonneg_left (E p).z_le (show 0 ≤ r + C + 2 by positivity)]
  obtain ⟨times, sp, m⟩ := (A.le_stop hw).1 le_rfl
  have late : A.stop w ≤ (r * r) ^ C * majorant p := le_of_forall_lt_imp_le_of_dense fun t l => (E p).moderate_le (by nlinarith) (by nlinarith) (times l)
    (m.moderate (times l) l (by nlinarith [spread_mono (c p) l.le]) (by nlinarith) (by grw [← a, mul_inv_cancel_right₀ (by positivity), size]))
  have : Real.log (w / δ) ≤ r := le_trans (by gcongr; linarith) log
  grw [(E p).least_le A six (fun _ => rfl) hδ narrow (by simpa), cap_le, this, late, (E p).z_le, ← h₂ r two, one]
  exact le_of_eq (by simp; ring)

theorem exists_gap (six : 6 ∣ N.size) (m : ℕ) : ∃ K : ℕ, ∀ L : ℕ, ∀ᶠ R : ℝ in atTop, ∃ D, DominatedSizeLE D (R ^ K) ∧ ∀ᶠ C : ℝ in atTop, ∀ p (A : Atoms (c p) N),
    D p ≤ A.stop ((R ^ m)⁻¹ / 2) - A.stop R + C * (c p).z ∧
    ∀ w ∈ Icc (R ^ m)⁻¹ (R ^ m), A.stop w - A.stop (R / 2) ≤ D p + 2 / R ^ L * majorant p + C * (c p).z := by
  obtain ⟨C, E⟩ := estimates U
  obtain ⟨k, dom⟩ := domLE_least U six
  obtain ⟨K, hK⟩ := (eventually_le_pow fun R => (R ^ (m + 2)) ^ k + (R ^ (m + 2)) ^ k + 1).exists
  refine ⟨K, fun L => ?_⟩
  set l := L + m + 2
  filter_upwards [eventually_ge_atTop 24, eventually_ge_atTop (N.size : ℝ), eventually_ge_atTop (C * (l + 2) : ℝ), eventually_ge_atTop (m + 2 + l : ℝ)]
    with R big size large larger
  have one : 1 ≤ R := by linarith
  have pow : R ≤ R ^ (m + 2) := le_self_pow₀ one (by omega)
  have inv (k : ℕ) : (R ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  set δ := (R ^ l)⁻¹
  have hδ : 0 < δ := by positivity
  set w₀ := (R ^ m)⁻¹ / 2
  have narrow : 12 * δ ≤ w₀ := calc
    _ ≤ R / 2 * (R ^ (m + 1))⁻¹ := by unfold δ; gcongr <;> first | omega | linarith
    _ = _ := by unfold w₀; field_simp; ring
  have small : w₀ ≤ R / 2 := by unfold w₀; grw [inv, one]
  have wide : (R ^ (m + 2))⁻¹ ≤ w₀ := by rw [pow_add, mul_inv, ← div_eq_mul_inv]; unfold w₀; gcongr; nlinarith
  have slow : log (R ^ (m + 2) / δ) ≤ R ^ (m + 2) := calc
    _ = (m + 2 + l) * log R := by rw [div_inv_eq_mul, ← pow_add, log_pow]; push_cast; rfl
    _ ≤ R ^ 2 := by grw [log_le_self (by positivity), larger, sq]
    _ ≤ _ := by gcongr; omega
  have dom {w} (a : w₀ ≤ w) (b : w ≤ R / 2) := dom hδ (inv l) (narrow.trans a) (wide.trans a) (by linarith) (by linarith) (by linarith) slow
  refine ⟨_, (((dom le_rfl small).sub (dom small le_rfl)).sub (((isConvex_majorant.dominatedSizeLE_of_sizeLE sizeLE_majorant).const_mul (R ^ L)⁻¹).mono ?_)).mono
    (hK R (by linarith)), ?_⟩
  · rw [mul_one, abs_of_pos (by positivity)]; exact inv L
  filter_upwards [eventually_ge_atTop (log (R / δ) + 2 * C + 2), eventually_ge_atTop (log (R ^ m / δ) + 2 * C + 2)] with C' h₁ h₂ p A
  have z := (c p).z_nonneg
  have pos := majorant_pos p
  have upper {w} (a : w₀ ≤ w) (b : w ≤ R / 2) : least (c p) N 1 δ (shell n N w) ≤ A.stop w + C * (c p).z + (R ^ L)⁻¹ * majorant p := by
    have hw : 0 < w := by linarith
    have : 1 + log (w / δ) ≤ (l + 2) * R := by
      rw [log_div hw.ne' hδ.ne', log_inv, log_pow]
      nlinarith [log_le_self hw.le, log_le_self (zero_le_one.trans one), l.cast_nonneg (α := ℝ)]
    grw [(E p).least_le A six (fun _ => rfl) hδ (narrow.trans a) (by simpa using inv l), cap_le, this]
    gcongr _ + ?_ * _
    calc _ = C * (l + 2) * R * δ := by simp; ring
      _ ≤ _ := by grw [large]; unfold δ; grw [show l ≥ L + 2 by omega]; exact le_of_eq (by field_simp; ring)
  refine ⟨?_, fun w ⟨a, b⟩ => ?_⟩
  · have := (E p).le_least A one_ne_zero hδ (narrow.trans small)
    rw [fibreWeight_one, mul_div_cancel₀ _ two_ne_zero] at this
    nlinarith [upper le_rfl small, le_cap_stop A hδ (show δ ≤ R by linarith) le_rfl le_rfl]
  have := (E p).le_least A one_ne_zero hδ narrow
  rw [fibreWeight_one] at this
  rw [div_eq_mul_inv 2]
  nlinarith [upper small le_rfl, le_cap_stop A hδ (show δ ≤ 2 * w₀ by linarith) ((mul_div_cancel₀ _ two_ne_zero).trans_le a) b]

theorem eventually_upto {φ : Test (Fin n) ℝ} (fits : N.Fits φ) (m : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ k : ℕ, ∀ᶠ R : ℝ in atTop, ∀ᶠ C : ℝ in atTop, ∀ p (A : Atoms (c p) N), ∀ w ∈ Icc (R ^ m)⁻¹ (R ^ m), ∀ s, Clean (c p) w s →
      |ages (c p) s φ| ≤ R ^ K * max (A.stop w - A.stop (R / 2)) 0 + (R ^ k)⁻¹ * majorant p + C * fibre (c p) N.size := by
  obtain ⟨C, E⟩ := estimates U
  filter_upwards [eventually_le_pow fun R => (2 * N.size * R ^ m) ^ C,
    eventually_le_pow (fun R => φ.seminorm (n + n + 2) * count n (2 * N.size * R ^ m)) (by intro b hb; unfold count; fun_prop)] with K h₁ h₂ k
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (φ.seminorm (C + (K + k + 1)) * (2 * N.size) ^ (K + k + 1))] with R two large
  filter_upwards [eventually_ge_atTop (R ^ K * φ.seminorm C + R ^ K * N.size + |φ 0|)] with C' hC p A w ⟨a, b⟩ s clean
  have one : 1 ≤ R ^ m := one_le_pow₀ (by linarith)
  have size : (1 : ℝ) ≤ N.size := mod_cast N.size_ne_zero.bot_lt
  have hw : 0 < w := lt_of_lt_of_le (by positivity) a
  have ht := clean.atomic.time_mem N.mod
  have mod := ((A.le_stop hw).1 le_rfl).2.2.moderate (R := 2 * N.size * R ^ m) ht (clean.lt A)
    (by nlinarith [spread_mono (c p) (clean.lt A).le, spread_stop A hw]) (by nlinarith) (by grw [← a, mul_inv_cancel_right₀ (by positivity)]; linarith)
  have main := abs_before_le A (E p) (by nlinarith) (by nlinarith) ht mod fits (by positivity)
    (fun _ => age_le A ht (R := R / 2) (by positivity)) (K + k + 1)
  rw [Chain.before_eq_upto _ _ ht, clean.atomic.radius_time N.mod] at main
  have pos := majorant_pos p
  have z := (c p).z_nonneg
  have le : (c p).z ≤ fibre (c p) N.size := le_add_of_nonneg_right ((c p).fibreWeight_nonneg _)
  have := z.trans le
  have := φ.seminorm_nonneg C
  have := φ.seminorm_nonneg (C + (K + k + 1))
  have time : _ ≤ fibre (c p) N.size := (abs_time_sub (N := N) clean.atomic).trans (le_add_of_nonneg_left z)
  rw [ages, ← sub_add_sub_cancel _ (φ 0 * (c p).time N.mod s), ← mul_sub]
  grw [abs_add_le, abs_mul, time, main, h₁ R two, h₂ R two, (clean.lt A).le, ← hC, le, (le_div_iff₀ (by positivity)).2 large]
  exact le_of_eq (by simp only [div_pow, mul_pow]; field_simp; ring)

omit U in
def Short (c : P → Chain n) (R : ℝ) (D : P → ℝ) : Prop :=
  ∃ N, ∃ w ∈ Ioc 0 R, ∃ C ≥ 0, ∀ p (A : Atoms (c p) N), D p ≤ C * (max (A.stop w - A.stop R) 0 + (c p).z)

theorem exists_short {ι : Type} (f : Finset ι) (g : ι → Test (Fin n) ℝ) (m : ℕ) : ∃ N ≠ 0, ∃ K : ℕ, ∀ k : ℕ, ∀ᶠ R : ℝ in atTop,
    ∃ D, 0 ≤ D ∧ DominatedSizeLE D (R ^ K) ∧ Short c R D ∧ ∃ C ≥ 0, ∀ p, ∀ w ∈ Icc (R ^ m)⁻¹ (R ^ m), ∀ s, Clean (c p) w s →
      ∑ φ ∈ f, |ages (c p) s (g φ)| ≤ D p + (R ^ k)⁻¹ / 2 * majorant p + C * fibre (c p) N := by
  set M := ∏ φ ∈ f, (g φ).level
  have : NeZero M := ⟨Finset.prod_ne_zero_iff.2 fun φ _ => (g φ).level_ne_zero⟩
  set N : Window := .of (6 * M) M
  have dv {φ} (m : φ ∈ f) : (g φ).level ∣ M := Finset.dvd_prod_of_mem _ m
  obtain ⟨K, upto⟩ := (f.eventually_all.2 fun φ k => eventually_upto U (N := N) (Window.fits_of_level (.mul_left (dv k) _) (dv k)) m).exists
  obtain ⟨L, gap⟩ := exists_gap U (N := N) ⟨M * M, mul_assoc ..⟩ m
  refine ⟨_, N.size_ne_zero, K + L + 2, fun k => ?_⟩
  filter_upwards [f.eventually_all.2 fun i m => upto i m (k + 1), gap (K + k + 1), eventually_ge_atTop 3, eventually_ge_atTop (f.card + 1 : ℝ), 
    eventually_ge_atTop ((f.card + 1) * 6 : ℝ)] with R upto ⟨D, dom, gap⟩ three card large
  obtain ⟨C, one, upto, gap⟩ := ((eventually_ge_atTop 1).and ((f.eventually_all.2 upto).and gap)).exists
  have inv : (R ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  refine ⟨_, fun p => ?_, ((dom.max (.zero le_rfl)).const_mul ((f.card + 1) * R ^ K)).mono ?_,
    ⟨N, (R ^ m)⁻¹ / 2, ⟨by positivity, by linarith⟩, (f.card + 1) * R ^ K * C, by positivity, fun p A => ?_⟩,
    (f.card + 1) * (R ^ K * C + C), by positivity, fun p w hw s clean => ?_⟩
  · dsimp; positivity
  · grw [abs_of_pos (by positivity), card, three]
    exact le_of_eq (by ring)
  all_goals have z := (c p).z_nonneg
  · rw [mul_assoc _ C]
    dsimp only
    gcongr
    exact max_le (by nlinarith [(gap p A).1, le_max_left (A.stop ((R ^ m)⁻¹ / 2) - A.stop R) 0, le_max_right (A.stop ((R ^ m)⁻¹ / 2) - A.stop R) 0]) (by positivity)
  obtain ⟨A⟩ : Nonempty (Atoms (c p) N) := inferInstance
  have pos := majorant_pos p
  have le : (c p).z ≤ fibre (c p) N.size := le_add_of_nonneg_right ((c p).fibreWeight_nonneg _)
  have := z.trans le
  have main : max (A.stop w - A.stop (R / 2)) 0 ≤ max (D p) 0 + 2 / R ^ (K + k + 1) * majorant p + C * fibre (c p) N.size := by
    refine max_le ?_ (by positivity)
    grw [(gap p A).2 w hw, le, ← le_max_left]
  grw [Finset.sum_le_card_nsmul _ _ _ fun φ m => upto φ m p A w hw s clean, nsmul_eq_mul]
  nth_grw 1 [(lt_add_one (f.card : ℝ)).le]
  have : (f.card + 1) * 6 / R ^ (k + 1) ≤ (R ^ k)⁻¹ := by grw [large]; exact le_of_eq (by field_simp; ring)
  grw [main, ← this]
  exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Boundary.Good
