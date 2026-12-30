import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.Basic

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real Filter
open BallForms (gauss)
open scoped SchwartzMap ENNReal

variable {n : ℕ} {c : Chain n} {r ν ν' : ℝ}

variable (c) in
structure Sparse (ν : ℝ) : Prop where
  one_le : 1 ≤ ν
  le {M : ℕ} {w : ℝ} {φ} (r : ℝ) : 0 < w → w ≤ M → Lives M w 0 φ → |c.mass 1 r φ - smear c r φ 0| ≤ w / M * ν

variable (n) in
theorem exists_bell_le : ∃ C > 0, ∀ (μ : Measure (Euc (Fin n))) [SFinite μ] (S : ℝ≥0∞), (∀ y, ∫⁻ x, .ofReal (round _ 1 (x - y)) ∂μ ≤ S) →
    ∫⁻ x, .ofReal (exp (-π * ‖x‖ ^ 2)) ∂μ ≤ .ofReal C * S := by
  have b := isBump_round (E := Euc (Fin n)) one_pos
  have p := b.integral_pos
  let Φ (y : Euc (Fin n)) := exp π * exp (-(π / 2) * ‖y‖ ^ 2) / ∫ u, round (Euc (Fin n)) 1 u
  have pos (y) : 0 ≤ Φ y := by positivity
  refine ⟨(∫ y, Φ y) + 1, by positivity, fun μ _ S h => ?_⟩
  calc _ ≤ ∫⁻ x, (∫⁻ y, .ofReal (Φ y * round _ 1 (x - y))) ∂μ := lintegral_mono fun x => ?_
    _ = ∫⁻ y, ∫⁻ x, .ofReal (Φ y * round _ 1 (x - y)) ∂μ := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ ≤ ∫⁻ y, .ofReal (Φ y) * S := lintegral_mono fun y => by
        simp only [ENNReal.ofReal_mul (pos y)]
        grw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
    _ ≤ _ := by
        rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
          (((integrable_bell pi_div_two_pos).const_mul _).div_const _) (.of_forall pos)]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  calc _ = ∫⁻ y, .ofReal (exp (-π * ‖x‖ ^ 2) / (∫ u, round (Euc (Fin n)) 1 u) * round _ 1 (x - y)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (((round _ 1).integrable.comp_sub_left x).const_mul _)
          (.of_forall fun y => mul_nonneg (by positivity) (b.nonneg _)), integral_const_mul, integral_sub_left_eq_self, div_mul_cancel₀ _ p.ne']
    _ ≤ _ := lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  obtain l | l := le_total 1 ‖x - y‖
  · simp [b.support l]
  simp only [Φ, ← exp_add]
  gcongr exp ?_ / _ * _
  · exact b.nonneg _
  have : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 := by nlinarith [norm_le_insert x y, norm_nonneg y, sq_nonneg (‖x‖ - 1)]
  nlinarith [pi_pos]

namespace Blurred

variable (B : Blurred c)

def int : (Fin B.j → ℤ) →+ Fin B.j → ℚ := (Int.castAddHom ℚ).compLeft _

theorem int_injective : Function.Injective B.int := Int.cast_injective.comp_left

def term (r : ℝ) (g : Euc (Fin n) → ℝ) (m : Fin B.j → ℤ) : ℝ :=
  exp (-π * B.size r (B.int m) ^ 2) * ∫ v, g (real (B.atom (B.int m)) + v) ∂gauss (blur c r)

theorem exists_measure (r : ℝ) : ∃ μ : Measure (Euc (Fin n)), SFinite μ ∧ ∀ g, Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
    ∫⁻ x, .ofReal (g x) ∂μ = ∑' m, .ofReal (B.term r g m) := by
  refine ⟨.sum fun m => ENNReal.ofReal (exp (-π * B.size r (B.int m) ^ 2)) • (gauss (blur c r)).map (real (B.atom (B.int m)) + ·), inferInstance,
    fun g hg pos le => ?_⟩
  rw [lintegral_sum_measure]
  congr 1 with m
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), term, ENNReal.ofReal_mul (exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (integrable_of_abs_le (by fun_prop) fun _ => (abs_of_nonneg (pos _)).trans_le (le _)) (.of_forall fun _ => pos _)]
  rfl

theorem term_anti (r p) {a b : ℕ} (l : a ≤ b) : B.term r (fun x => exp (-π * ‖x‖ ^ 2)) (b • p) ≤ B.term r (fun x => exp (-π * ‖x‖ ^ 2)) (a • p) := by
  obtain ⟨P, hP, H⟩ := exists_integral_bell (blur_nonneg c r) (real (B.atom (B.int p)))
  have := B.size_nonneg r (B.int p)
  simp only [term, map_nsmul, size_nsmul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, H]
  simp only [neg_mul]
  gcongr

end Blurred

variable (n) in
theorem exists_sparse : ∃ C > 0, ∀ {c : Chain n} {S : ℝ}, Blurred c → 1 ≤ S → (∀ r, c.mass 1 r (bump (round _ 1) 1 0) ≤ S) → Sparse c (C * S) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_bell_le n
  have b := isBump_round (E := Euc (Fin n)) one_pos
  refine ⟨2 * exp π * C + 1, by positivity, fun {c S} B hS h => ⟨one_le_mul_of_one_le_of_one_le (by simp; positivity) hS, fun {M w φ} r hw wM sm => ?_⟩⟩
  have total (r) : ∑' m, ENNReal.ofReal (B.term r (fun x => exp (-π * ‖x‖ ^ 2)) m) ≤ .ofReal (C * S) := by
    obtain ⟨μ, _, e⟩ := B.exists_measure r
    rw [← e _ (by fun_prop) (fun _ => exp_nonneg _) fun x => exp_le_one_iff.2 (by simp; positivity), ENNReal.ofReal_mul hC.le]
    refine H μ _ fun y => ?_
    have S := B.hasSum r (bump (round _ 1) 1 (vec y 0))
    have le := mass_gap_nonneg (c := c) b 1 1 r (vec y 0)
    rw [gap_eq, map_sub, sub_nonneg] at le
    grw [e _ (by fun_prop) (fun _ => b.nonneg _) fun _ => b.le_one _, ← h r, ← le, ← S.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (B.share_nonneg (b.bump_nonneg _)) S.summable, ← ENNReal.tsum_comp_le_tsum_of_injective B.int_injective]
    refine (tsum_congr fun m => ?_).le
    have : finite (B.atom (B.int m)) ∈ lattice (Fin n) 1 := B.mem_lattice.2 ⟨m, by ext; simp [Blurred.int]⟩
    simp [Blurred.term, Blurred.share, smear, bump_apply, this]
  obtain ⟨k, k₁, k₂⟩ : ∃ k : ℕ, M / w / 2 < k ∧ k ≤ M / w := ⟨_, Nat.div_two_lt_floor ((one_le_div hw).2 wM), Nat.floor_le (by positivity)⟩
  have hM := hw.trans_le wM
  have hk : (0 : ℝ) < k := lt_trans (by positivity) k₁
  obtain ⟨r', e⟩ : ∃ r', exp ((r' - r) / c.z) = k / M :=
    ⟨r + c.z * log (k / M), by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ B.z_pos.ne', exp_log (by positivity)]⟩
  have sum : HasSum (fun m : {m : Fin B.j → ℤ // m ≠ 0} => B.share r φ (B.int (M • m.1))) (c.mass 1 r φ - smear c r φ 0) := by
    have inj := B.int_injective.comp (smul_right_injective _ (Nat.cast_pos.1 hM).ne')
    have := hasSum_ite_sub_hasSum (B.hasSum r φ) 0
    rw [B.share_zero, ← (inj.comp (Subtype.val_injective (p := (· ≠ 0)))).hasSum_iff] at this
    · exact this.congr_fun fun m => (ite_eq_right fun z => m.2 (inj (z.trans (by simp)))).symm
    refine fun t out => ite_eq_left_iff.2 fun ne => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => by_contra fun z => out ?_))
    obtain ⟨m, rfl⟩ := (B.mem_lattice (t := t) (d := M)).1 (by simpa using sm.mem z)
    exact ⟨⟨m, fun z => ne (by ext; simp [z])⟩, by ext; simp [Blurred.int]⟩
  have le (m) : |B.share r φ (B.int (M • m))| ≤ exp π * B.term r' (fun x => exp (-π * ‖x‖ ^ 2)) (k • m) := by
    have : B.size r (B.int (M • m)) = B.size r' (B.int (k • m)) := by simp only [map_nsmul, B.size_nsmul, B.size_eq r r', e]; field_simp
    rw [Blurred.share, abs_mul, abs_exp, this, Blurred.term, mul_left_comm, integral_blur (by fun_prop) r' r, e, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (f := fun v => φ (B.atom (B.int (M • m)) + vec v 0))
      (.const_mul (integrable_of_abs_le (K := 1) (by fun_prop) fun _ => by simp; positivity) _) (.of_forall fun v => ?_)) (exp_nonneg _)
    by_cases z : φ (B.atom (B.int (M • m)) + vec v 0) = 0
    · rw [z, norm_zero]; positivity
    have : real (B.atom (B.int (k • m))) + (k / M : ℝ) • v = (k / M : ℝ) • (real (B.atom (B.int (M • m)) + vec v 0) - real 0) := by
      simp only [map_nsmul, map_add, map_zero, real_vec]
      match_scalars <;> field_simp
    have : ‖real (B.atom (B.int (k • m))) + (k / M : ℝ) • v‖ ≤ 1 := by
      grw [this, norm_smul, sm.near z, norm_of_nonneg (by positivity), k₂]
      exact le_of_eq (by field_simp)
    refine (sm.abs_le _).trans ?_
    grw [neg_mul, this, ← exp_add]
    simp
  have := (tsum_smul_le _ (fun p a b _ l => ENNReal.ofReal_le_ofReal (B.term_anti r' p l)) k).trans (total r')
  have : k * |c.mass 1 r φ - smear c r φ 0| ≤ exp π * (C * S) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hk.le, ENNReal.ofReal_mul (exp_nonneg _), ENNReal.ofReal_natCast]
    grw [← this, mul_left_comm, ← ENNReal.tsum_mul_left, ← enorm_eq_ofReal_abs, ← sum.tsum_eq, enorm_tsum_le_tsum_enorm]
    gcongr with m
    grw [enorm_eq_ofReal_abs, le, ENNReal.ofReal_mul (exp_nonneg _)]
  grw [(le_div_iff₀' hk).2 this, ← k₁, ← le_add_of_nonneg_right (a := 2 * exp π * C) zero_le_one]
  exact le_of_eq (by field_simp)

end Grand.Entry
