import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes.Radial

open Grand Real Set Filter Topology FormsAsCovers.Graph.GraphBandOrders

variable {d : ℕ} {σ τ a b : ℝ} {f g : ℝ → ℝ} {K U : Set ℝ}

variable (d) in
def translates : Submodule ℝ (ℝ → ℝ) := .span ℝ (range fun t σ => profile d (σ - t))

theorem mem_translates (c t : ℝ) : (fun σ => c * profile d (σ - t)) ∈ translates d := Submodule.smul_mem _ c (Submodule.subset_span ⟨t, rfl⟩)

theorem seed_mem (two : d ≤ 2) {x : Euc (Fin d)} (h : 1 ≤ ‖x‖) : seed x ≤ gauss ((2⁻¹ : ℝ) • x) ∧ gauss ((2⁻¹ : ℝ) • x) ≤ 11 * seed x := by
  have e : gauss ((2⁻¹ : ℝ) • x) = exp (3 / 4 * π * ‖x‖ ^ 2) * gauss x := by simp [gauss, norm_smul, ← exp_add]; ring
  have a : 11 / 2 ≤ exp (3 / 4 * π * ‖x‖ ^ 2) := by grw [← h, ← pi_gt_three, ← quadratic_le_exp_of_nonneg] <;> norm_num
  have b : (2 : ℝ) ^ d ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two two
  have c : gauss ((2 : ℝ) • x) ≤ gauss x := exp_le_exp.2 (by rw [norm_smul, Real.norm_two]; nlinarith [mul_nonneg pi_pos.le (sq_nonneg ‖x‖)])
  rw [seed, e]
  constructor <;> nlinarith [gauss_pos x, mul_pos (pow_pos two_pos d) (gauss_pos ((2 : ℝ) • x)), pow_pos (two_pos (α := ℝ)) d]

variable [NeZero d]

theorem exists_rapid (m : f ∈ translates d) (K : ℕ) : ∃ M, Decays K M f := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨t, rfl⟩ := m; exact ⟨_, (decays_profile d K).choose_spec.translate t⟩
  | zero => exact Graph.GraphBandOrders.exists_decays contDiff_const .zero K
  | add _ _ _ _ p q => exact ⟨_, p.choose_spec.add q.choose_spec⟩
  | smul c _ _ p => exact ⟨_, p.choose_spec.mul c⟩

theorem exists_decays (m : f ∈ translates d) : ∃ M, Decays 1 M f := exists_rapid ‹_› 1

theorem continuous_of_mem (m : f ∈ translates d) : Continuous f := (exists_decays m).choose_spec.continuous

theorem mirror_mem (m : f ∈ translates d) : (fun σ => exp σ * f (-σ)) ∈ translates d := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨t, rfl⟩ := m
    convert mem_translates (d := d) (exp (-t)) (-t) using 2 with σ
    rw [profile_eq (σ - -t), ← mul_assoc, ← exp_add]; ring_nf
  | zero => simpa using mem_translates (d := d) 0 0
  | add _ _ _ _ p q => simpa [mul_add] using! add_mem p q
  | smul c _ _ p => simpa [mul_left_comm _ c] using! (translates d).smul_mem c p

variable (two : d ≤ 2)
include two

theorem steep (l : σ ≤ τ) (neg : τ ≤ 0) : profile d σ ≤ 11 * exp (-(π / 4 * (exp (-σ / d) ^ 2 - exp (-τ / d) ^ 2))) * profile d τ := by
  refine hasSum_le (fun v => ?_) (isPair_seed.hasSum ..).summable.hasSum ((isPair_seed.hasSum ..).summable.hasSum.mul_left _)
  obtain rfl | z := eq_or_ne v 0
  · simp
  have big {σ} (l : σ ≤ 0) := seed_mem two ((one_le_norm z).trans (le_norm_node l (.refl ℝ _) v))
  have more : 0 ≤ exp (-σ / d) ^ 2 - exp (-τ / d) ^ 2 := sub_nonneg.2 (by gcongr)
  grw [(big (l.trans neg)).1, mul_right_comm, ← (big neg).2]
  simp only [gauss, norm_smul, norm_node, ← exp_add, exp_le_exp, norm_inv, Real.norm_two]
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le more) (sub_nonneg.2 (one_le_pow₀ (n := 2) (one_le_norm z)))]

theorem rises (l : σ ≤ τ) (neg : τ ≤ 0) : profile d σ ≤ 11 * profile d τ := (steep two l neg).trans <| mul_le_mul_of_nonneg_right
  (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (sub_nonneg.2 (by gcongr)))))) (profile_pos two τ).le

theorem exists_dominant (m : f ∈ translates d) (b) : ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ σ ≥ b, |f σ| * profile d (b - t) ≤ C * profile d (σ - t) := by
  have pos (σ) := (profile_pos two σ).le
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨u, rfl⟩ := m
    obtain ⟨M, h⟩ := decays_profile d 1
    have M0 := h.nonneg
    have le (σ x) (l : -|σ| ≤ x) : profile d σ ≤ M * exp x := (le_of_abs_le (h.abs_le σ)).trans (by gcongr; simpa)
    refine ⟨11 * M * (1 + exp (b - u)), by positivity, (eventually_ge_atTop u).mono fun t far σ l => ?_⟩
    have := pos (σ - t)
    rw [abs_of_nonneg (pos _)]
    obtain k | k := le_total σ t
    · refine (mul_le_mul (le _ 0 (by simp)) (rises two (sub_le_sub_right l t) (sub_nonpos.2 k)) (pos _) (by positivity)).trans ?_
      rw [exp_zero]; linarith [show 0 ≤ M * exp (b - u) * profile d (σ - t) by positivity]
    have first : profile d (σ - u) ≤ 11 * exp (t - u) * profile d (σ - t) := by
      grw [profile_eq (σ - u), profile_eq (σ - t), rises two (show -(σ - u) ≤ -(σ - t) by linarith) (by linarith), ← sub_add_sub_cancel σ t u, exp_add]; linarith
    refine (mul_le_mul first (le _ _ (neg_abs_le _)) (pos _) (by positivity)).trans ?_
    rw [← sub_add_sub_cancel b t u, exp_add]; linarith [mul_nonneg M0 this]
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨A, A0, p⟩, B, B0, q⟩ := And.intro p q
    exact ⟨A + B, by positivity, (p.and q).mono fun t h σ l => (mul_le_mul_of_nonneg_right (abs_add_le ..) (pos _)).trans (by linarith [h.1 σ l, h.2 σ l])⟩
  | smul c _ _ p =>
    obtain ⟨A, A0, p⟩ := p
    exact ⟨|c| * A, by positivity, p.mono fun t h σ l => by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h σ l) (abs_nonneg c)⟩

theorem exists_switch (m : f ∈ translates d) (lt : a < b) {ε} (p : 0 < ε) : ∃ g ∈ translates d, (∀ σ, 0 < g σ) ∧ (∀ σ ≤ a, g σ < ε) ∧ ∀ σ ≥ b, |f σ| < g σ := by
  obtain ⟨C, C0, big⟩ := exists_dominant two m b
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have far : Tendsto (fun t => π / 4 * (exp (-(a - t) / d) ^ 2 - exp (-(b - t) / d) ^ 2)) atTop atTop := .const_mul_atTop (by positivity) <|
    (((tendsto_pow_atTop two_ne_zero).comp (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const d0))).const_mul_atTop
      (sub_pos.2 (by gcongr : exp (-b / d) ^ 2 < exp (-a / d) ^ 2))).congr fun t => by
        simp only [Function.comp_apply, id, sub_mul, ← mul_pow, ← exp_add]; ring_nf
  obtain ⟨t, ⟨big, late⟩, small⟩ := ((big.and (eventually_ge_atTop b)).and
    ((((tendsto_exp_neg_atTop_nhds_zero.comp far).const_mul 11).const_mul (C + 1)).eventually_lt_const (u := ε) (by simpa))).exists
  have pos := profile_pos two
  have q := pos (b - t)
  refine ⟨_, mem_translates ((C + 1) / profile d (b - t)) t, fun σ => mul_pos (by positivity) (pos _), fun σ l => lt_of_le_of_lt ?_ small, fun σ l => ?_⟩
  · grw [steep two (show σ - t ≤ b - t by linarith) (sub_nonpos.2 late), l]
    exact le_of_eq (by rw [Function.comp_apply]; field_simp)
  · rw [div_mul_eq_mul_div, lt_div_iff₀ q]; linarith [big σ l, pos (σ - t)]

theorem exists_signs (k : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) : ∃ f ∈ translates d, (∀ σ ∈ K, 0 < f σ) ∧ ∀ σ ∉ U, f σ < 0 := by
  obtain ⟨⟨δ, δ0, thick⟩, R, bound⟩ := And.intro (k.exists_cthickening_subset_open o sub) k.isBounded.exists_norm_le
  simp only [Real.norm_eq_abs, abs_le] at bound
  let L := Icc (-(R + 1)) (R + 1) \ U
  have step {K L : Set ℝ} {f x} (c : IsCompact L) (m : f ∈ translates d) (p : ∀ σ ∈ K, σ ≤ x → 0 < f σ) (q : ∀ σ ∈ L, σ ≤ x → f σ < 0) (gap : ∀ σ ∈ L, σ ≤ x + δ / 2 → σ ≤ x - δ / 2) :
      ∃ g ∈ translates d, (∀ σ ∈ K, 0 < g σ) ∧ ∀ σ ∈ L, σ ≤ x + δ / 2 → g σ < 0 := by
    obtain ⟨ε, ε0, low⟩ := (c.inter_right isClosed_Iic).exists_forall_le' (continuous_of_mem m).fun_neg.continuousOn fun σ i => neg_pos.2 (q σ i.1 i.2)
    obtain ⟨g, i, pos, small, big⟩ := exists_switch two m (show x - δ / 2 < x by linarith) ε0
    refine ⟨f + g, add_mem m i, fun σ i => (le_total σ x).elim (fun l => add_pos (p σ i l) (pos σ)) fun l => ?_, fun σ i l => ?_⟩ <;> rw [Pi.add_apply]
    · linarith [(abs_lt.1 (big σ l)).1]
    · linarith [small σ (gap σ i l), low σ ⟨i, show σ ≤ x by linarith [gap σ i l]⟩]
  have sweep (n : ℕ) : ∃ f ∈ translates d, (∀ σ ∈ K, σ ≤ -(R + 2) + n * (δ / 2) → 0 < f σ) ∧ ∀ σ ∈ L, σ ≤ -(R + 2) + n * (δ / 2) → f σ < 0 := by
    induction n with
    | zero => exact ⟨0, zero_mem _, fun σ i l => by push_cast at l; linarith [(bound σ i).1], fun σ i l => by push_cast at l; linarith [i.1.1]⟩
    | succ n h =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      generalize -(R + 2) + n * (δ / 2) = x at h
      obtain ⟨f, m, p, q⟩ := h
      by_cases! gap : ∀ σ ∈ L, σ ≤ x + δ / 2 → σ ≤ x - δ / 2
      · exact (step (isCompact_Icc.diff o) m p q gap).imp fun _ h => ⟨h.1, fun σ i _ => h.2.1 σ i, h.2.2⟩
      obtain ⟨τ, out, u, v⟩ := gap
      obtain ⟨g, m, p, q⟩ := step (K := L) k (neg_mem m) (fun σ i l => neg_pos.2 (q σ i l)) (fun σ i l => neg_lt_zero.2 (p σ i l)) fun σ i l => not_lt.1 fun lt =>
        out.2 (thick (Metric.mem_cthickening_of_dist_le τ σ δ K i (abs_le.2 ⟨by linarith, by linarith⟩)))
      exact ⟨-g, neg_mem m, fun σ i l => neg_pos.2 (q σ i l), fun σ i _ => neg_lt_zero.2 (p σ i)⟩
  obtain ⟨n, long⟩ := exists_nat_ge ((2 * R + 3) / (δ / 2))
  rw [div_le_iff₀ (half_pos δ0)] at long
  obtain ⟨f, m, p, q⟩ := sweep n
  obtain ⟨ε, ε0, low⟩ := k.exists_forall_le' (continuous_of_mem m).continuousOn fun σ i => p σ i (by linarith [(bound σ i).2])
  obtain ⟨g, i, pos, small, big⟩ := exists_switch two m (lt_add_one R) (half_pos ε0)
  obtain ⟨h, j, pos', small', big'⟩ := exists_switch two (mirror_mem m) (lt_add_one R) (div_pos (half_pos ε0) (exp_pos R))
  refine ⟨_, sub_mem (sub_mem m i) (mirror_mem j), fun σ i => ?_, fun σ out => ?_⟩ <;> rw [Pi.sub_apply, Pi.sub_apply]
  · linarith [low σ i, small σ (bound σ i).2, (lt_div_iff₀' (exp_pos R)).1 (small' (-σ) (neg_le.1 (bound σ i).1)),
      mul_le_mul_of_nonneg_right (exp_le_exp.2 (bound σ i).2) (pos' (-σ)).le]
  have := mul_pos (exp_pos σ) (pos' (-σ))
  obtain u | u := le_total (R + 1) σ
  · linarith [lt_of_abs_lt (big σ u)]
  obtain v | v := le_total (R + 1) (-σ)
  · have := lt_of_abs_lt (big' _ v)
    rw [neg_neg, exp_neg, inv_mul_lt_iff₀ (exp_pos σ)] at this
    linarith [pos σ]
  · linarith [pos σ, q σ ⟨⟨neg_le.1 v, u⟩, out⟩ (by linarith)]

theorem exists_between {ψ : ℝ → ℝ} (c : Continuous ψ) (s : HasCompactSupport ψ) (nonneg : 0 ≤ ψ) {ε} (p : 0 < ε) :
    ∃ f ∈ translates d, (∃ C ≥ 0, ∀ σ, f σ ≤ C * ψ σ) ∧ ∀ σ, ε * profile d σ ≤ ψ σ → profile d σ ≤ f σ := by
  have cont := (decays_profile d 0).choose_spec.continuous
  have ratio {f g : ℝ → ℝ} {K} (k : IsCompact K) (a : Continuous f) (b : Continuous g) (pos : ∀ σ ∈ K, 0 < g σ) : ∃ C ≥ 0, ∀ σ ∈ K, f σ ≤ C * g σ :=
    let ⟨C, h⟩ := k.bddAbove_image (a.continuousOn.div b.continuousOn fun σ i => (pos σ i).ne')
    ⟨|C|, abs_nonneg C, fun σ i => (div_le_iff₀ (pos σ i)).1 ((h ⟨σ, i, rfl⟩).trans (le_abs_self C))⟩
  have pos {ε} (p : 0 < ε) (σ) (i : ε * profile d σ ≤ ψ σ) := (mul_pos p (profile_pos two σ)).trans_le i
  have compact {ε} (p : 0 < ε) : IsCompact {σ | ε * profile d σ ≤ ψ σ} := s.of_isClosed_subset (isClosed_le (by fun_prop) c) fun σ i => subset_tsupport _ (pos p σ i).ne'
  obtain ⟨f, m, inside, outside⟩ := exists_signs two (compact p) (isOpen_lt (f := (ε / 2 * profile d ·)) (by fun_prop) c)
    fun σ i => (mul_lt_mul_of_pos_right (half_lt_self p) (profile_pos two σ)).trans_le i
  obtain ⟨⟨A, A0, a⟩, B, B0, b⟩ := And.intro (ratio (compact p) cont (continuous_of_mem m) inside) (ratio (compact (half_pos p)) (continuous_of_mem m) c (pos (half_pos p)))
  refine ⟨A • f, Submodule.smul_mem _ A m, ⟨A * B, by positivity, fun σ => (mul_le_mul_of_nonneg_left ?_ A0).trans (mul_assoc ..).ge⟩, a⟩
  exact (lt_or_ge (ε / 2 * profile d σ) (ψ σ)).elim (b σ ·.le) fun l => (outside σ l.not_gt).le.trans (mul_nonneg B0 (nonneg σ))

end FormsAsCovers.Summit.Far.Boxes.Radial
