import Gln.GaussianModel.AllRanks.HodgeSign.CutComparison

namespace Grand.HodgeSignConclusion

open MeasureTheory Set Filter Topology Real Tube Entry Limit AtomicBall

open scoped SchwartzMap

variable {n M : ℕ} [NeZero M] {N : Window} {c : Chain n} {χ : AtomicBall n N → ℝ} {R t τ a : ℝ}

theorem exists_gt_mem_times (m : t ∈ c.times M) : ∃ τ ∈ c.times M, t < τ := ((c.isOpen_times M).eventually_mem m).exists_gt.imp fun _ => And.symm

theorem Cut.anchored (h : Cut R χ) (i : c.InTube) : ∃ R τ, Anchor R χ c τ := by
  obtain ⟨τ, m, r⟩ := (c.inTube_iff N).1 i
  obtain ⟨r, l⟩ := exists_heightLE r
  obtain ⟨J, -, hJ⟩ := anchor_of_height n
  exact ⟨_, τ, hJ (R := max R (max r N.size)) (h.mono (by simp)) (by simp) ⟨m, l.mono (by simp)⟩⟩

theorem Cut.hasHalf (h : Cut R χ) (i : c.InTube) {φ : Test (Fin n) ℝ} (f : N.Fits φ) : HasTotal (fun t => along χ c t * c.mass N.mod t φ) (φ 0) (half χ φ c) :=
  let ⟨_, _, a⟩ := h.anchored i
  let ⟨_, _, _, l⟩ := anchor_half n
  (l a f).1

theorem Cut.hasHodge (h : Cut R χ) (i : c.InTube) (φ : 𝓢(Euc (Fin n), ℝ)) : HasTotal (fun t => along χ c t * (c.ball N t).zeroMass φ) (φ 0) (hodge χ φ c) :=
  let ⟨_, _, a⟩ := h.anchored i
  let ⟨_, _, _, l⟩ := anchor_hodge n
  (l a φ).1

theorem half_sub_before {χ : AtomicBall n (.sym M) → ℝ} (h : Cut R χ) (m : τ ∈ c.fullTimes M) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) :
    half χ φ c - c.before M τ φ = ∫ t in c.fullTimes M, (χ (c.ball _ t) - (Iic τ).indicator 1 t) * c.mass M t φ := by
  rw [← ((h.hasHalf (inTube_of_full m) (Window.fits_of_level l l)).sub (hasTotal_before m.1 φ)).2, ← integral_indicator isOpen_fullTimes.measurableSet]
  refine integral_congr_ae ((ae_full M c).mono fun t e => ?_)
  by_cases f : t ∈ c.fullTimes M
  · simp [f, along, f.1, sub_mul]
  by_cases a : t ∈ c.times M
  · simp [f, along, a, h.of_rank (mt (e a) f), not_lt.1 fun l => f ⟨a, τ, l, rank_of_full m⟩]
  · simp [f, along, a, show ¬t ≤ τ from fun l => a (c.isLowerSet_times M l m.1)]

theorem half_mirror (i : c.InTube) (j : ℤ) {φ : Test (Fin n) ℝ} (l : φ.level ∣ M) :
    half (exactCut (.sym M) j 0) φ c.mirror = c.G (Test.mirror φ) - half (exactCut (.sym M) (-j) 0) (Test.mirror φ) c := by
  obtain ⟨τ, m⟩ : ∃ τ, τ ∈ c.fullTimes M := let ⟨t, a, b⟩ := (c.inTube_iff (.sym M)).1 i; (exists_gt_mem_times (M := M) a).imp fun _ h => ⟨h.1, t, h.2, b⟩
  have a := half_sub_before (cut_exact n _ j) (c.flip_mem M m) l
  have b := half_sub_before (cut_exact n _ (-j)) m ((Test.level_mirror_dvd φ).trans l)
  rw [c.integral_fullTimes, ← neg_inj, ← integral_neg] at a
  have e := a.trans ((setIntegral_congr_ae isOpen_fullTimes.measurableSet ?_).trans b.symm)
  · linarith [c.before_flip M m φ]
  filter_upwards [c.mass_flip M, density_flip M c, volume.ae_ne τ] with t u v ne f
  simp only [u f, exactCut_zero, v f, indicator, mem_Iic, (c.strictAntiOn_flip M).le_iff_ge f m, Pi.one_apply]
  have := stepAt_inv (density_pos (rank_of_full f)) (-j)
  rw [neg_neg] at this
  rcases ne.lt_or_gt with h | h <;> simp only [this, h.le, h.not_ge, ite_true, ite_false] <;> ring

variable (n) in
theorem hodge_sub_le : ∃ k C, ∀ {N R} {c : Chain n} {χ : AtomicBall n N → ℝ}, Cut R χ → c.InTube → ∀ φ ψ : 𝓢(Euc (Fin n), ℝ), ψ 0 = 1 →
    |hodge χ φ c - φ 0 * hodge χ ψ c| ≤ C * Schwartz.size k (φ + -φ 0 • ψ) * (4 * c.z) := by
  obtain ⟨k, C, p, l⟩ := zeroMass_le n
  refine ⟨k, C, fun {N R c χ} h i φ ψ one => ?_⟩
  rw [← ((h.hasHodge i φ).sub ((h.hasHodge i ψ).mul (φ 0))).2, ← (integral_twoSidedDecay c).2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (G := ℝ) ((integral_twoSidedDecay c).1.const_mul _) (.of_forall fun t => ?_)
  have j (φ : 𝓢(Euc (Fin n), ℝ)) := integrable_of_abs_le (μ := BallForms.gauss (c.ball N t).q') φ.continuous (φ.norm_le_seminorm ℝ)
  have e : (c.ball N t).zeroMass ⇑(φ + -φ 0 • ψ) = (c.ball N t).zeroMass φ + -φ 0 * (c.ball N t).zeroMass ψ :=
    (integral_add (j φ) ((j ψ).const_mul _)).trans (congrArg _ (integral_const_mul ..))
  obtain ⟨a, b⟩ := l (c.ball N t) (φ + -φ 0 • ψ)
  rw [sqrt_trace] at a b
  calc _ = ‖along χ c t * (c.ball N t).zeroMass ⇑(φ + -φ 0 • ψ)‖ := by rw [e, one]; congr 1; ring
    _ ≤ 1 * |(c.ball N t).zeroMass ⇑(φ + -φ 0 • ψ)| := norm_mul_le_of_le ((abs_of_nonneg (h.along_mem c t).1).trans_le (h.along_mem c t).2) le_rfl
    _ ≤ _ := (one_mul _).trans_le <| (le_total _ _).elim (abs_le_of_sqrt_one_add_spread_mul_le a) fun s => by
      simpa [one] using b.trans (mul_le_mul_of_nonneg_left (spread_le_sq_mul_of_spread_le le_rfl s) (mul_nonneg p.le (Schwartz.size_nonneg _ _)))

theorem shapeLE_exp_four_mul_of_time_le (s : 0 < c.z) (h : (c.ball N t).ShapeLE R) (a : t ≤ τ) (b : τ ≤ t + 2 * c.z) : (c.ball N τ).ShapeLE (exp 4 * R) := by
  obtain ⟨f, e, h⟩ := h
  have a := div_nonneg (sub_nonneg.2 a) s.le
  have b := (div_le_iff₀ s).2 (sub_le_iff_le_add'.2 b)
  rw [ball_eq_move s N t τ, ← e, move_ball]
  refine ⟨_, rfl, ?_⟩
  rw [FramedBall.move, BallForms.coords_flow]
  exact h.flow (exp_pos _) (exp_le_exp.2 (by linarith)) (by rw [← exp_neg]; exact exp_le_exp.2 (by linarith))

theorem exists_stays (s : c.z = 0) (m : t ∈ c.times N.mod) (r : (c.ball N t).rank = n) : ∃ τ > t, τ ∈ c.times N.mod ∧ ∀ u ∈ Ioo t τ, c.ball N u = c.ball N t := by
  let D := (fun u => (c.ball N u).density) '' {u | u ∈ c.times N.mod ∧ t < u}
  have ne : D.Nonempty := Nonempty.image _ (exists_gt_mem_times m)
  have lo : (c.ball N t).density ∈ lowerBounds D := forall_mem_image.2 fun _ h => (precedes h.1 h.2.le).density_le
  obtain ⟨_, ⟨τ, ⟨mτ, lt⟩, rfl⟩, l⟩ := exists_lt_of_csInf_lt ne (lt_two_mul_self ((density_pos r).trans_le (le_csInf ne lo)))
  have key {u} (a : t < u) (b : u ≤ τ) : c.atoms N τ = c.atoms N u := by
    have mu := c.isLowerSet_times _ b mτ
    rw [← c.points_ball N s mτ, ← c.points_ball N s mu, (isSharp_of_z s N u).eq_of_density (isSharp_of_z s N τ) (points_mono s mτ b)
      (l.trans_le (mul_le_mul_of_nonneg_left (csInf_le ⟨_, lo⟩ ⟨u, ⟨mu, a⟩, rfl⟩) zero_le_two))]
  refine ⟨τ, lt, mτ, fun u h => ?_⟩
  rw [c.ball_of_sharp N s, c.ball_of_sharp N s, ← key h.1 h.2.le, (c.atoms_mono N lt.le).antisymm fun x hx => ?_]
  exact c.mem_atoms_of_forall_gt N fun v a => c.atoms_mono N (min_le_left v τ) (key (lt_min a lt) (min_le_right _ _) ▸ hx)

theorem exists_good {p : ℝ → Prop} (h : ∀ᵐ t, p t) (l : t < τ) : ∃ u ∈ Ioo t τ, p u :=
  Measure.exists_mem_of_measure_ne_zero_of_ae (by simpa) (ae_restrict_of_ae h)

theorem le_size_sym : (M : ℝ) ≤ (Window.sym M).size := den_le_size (.sym M)

variable (n) in
theorem omegaStar_mirror : ∃ J, Pol J ∧ ∀ {M} [NeZero M] {R : ℝ} {c : Chain n}, (Window.sym M).size ≤ R → c ∈ OmegaStar (.sym M) R → c.mirror ∈ OmegaStar (.sym M) (J R) := by
  obtain ⟨C, hC⟩ := shapeLE_flip n
  refine ⟨_, (pol_id.max ((Bounded.const (exp 4)).mul pol_id)).big.pow C, fun {M _ R c} l ⟨t, m, h⟩ => ?_⟩
  obtain ⟨τ, lt, mτ, near⟩ : ∃ τ > t, τ ∈ c.times M ∧ ∀ u ∈ Ioo t τ, (c.ball (.sym M) u).ShapeLE (max R (exp 4 * R)) := by
    rcases c.z_nonneg.eq_or_lt' with s | s
    · obtain ⟨τ, a, b, e⟩ := exists_stays s m h.rank_eq
      exact ⟨τ, a, b, fun u m => e u m ▸ h.mono le_sup_left⟩
    · exact ⟨t + 2 * c.z, by linarith, mem_times_of_pos s _ _, fun u b => (shapeLE_exp_four_mul_of_time_le s h b.1.le b.2.le).mono le_sup_right⟩
  obtain ⟨u, b, e⟩ := exists_good (hC M c _ ((le_size_sym.trans l).trans (le_max_left R (exp 4 * R)))) lt
  have f : u ∈ c.fullTimes M := ⟨c.isLowerSet_times M b.2.le mτ, t, b.1, h.rank_eq⟩
  exact ⟨_, (c.flip_mem M f).1, e f (near u b)⟩

variable (n) in
theorem exists_wide : ∃ θ : Test (Fin n) ℝ, θ.level ∣ 1 ∧ ∀ {c : Chain n}, 0 < c.z → ∀ (M) [NeZero M] t, bellMass (blur c t) ≤ 2 * c.mass M t (Test.mirror θ) := by
  obtain ⟨ρ, p, small⟩ : ∃ ρ > 0, exp (-(ρ ^ 2)) ≤ 2⁻¹ / 2 ^ n := ((eventually_gt_atTop 0).and
    ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)).eventually_le_const (by positivity))).exists
  let b : ContDiffBump (0 : Euc (Fin n)) := ⟨ρ, ρ + 1, p, lt_add_one ρ⟩
  obtain ⟨f, e⟩ : ∃ f : 𝓢(Euc (Fin n), ℝ), ⇑f = b := ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, rfl⟩
  refine ⟨Test.mirror (Test.cell f 0 1), by simpa using Test.level_mirror_dvd (Test.cell f 0 1), fun {c} s M _ t => ?_⟩
  rw [show Test.mirror (Test.mirror (Test.cell f 0 1)) = Test.cell f 0 1 by
    ext x; by_cases h : 𝔸.finite x ∈ 𝔸.lattice _ 1 <;> simp [Test.mirror_mirror, Test.cell_of_mem, Test.cell_of_notMem, e, b.neg, h]]
  have i := integrable_of_abs_le (μ := BallForms.gauss (blur c t)) f.continuous (f.norm_le_seminorm ℝ)
  have j := (integrable_of_abs_le (μ := BallForms.gauss (blur c t)) (by fun_prop) fun v => abs_bell_le (‖v‖ / 2)).const_mul (2⁻¹ / 2 ^ n)
  have split : bellMass (blur c t) ≤ _ := integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) (i.add j) (.of_forall fun v => by
    rcases le_total ‖v‖ ρ with h | h
    · exact le_add_of_le_of_nonneg (by rw [e, b.one_of_mem_closedBall (by simpa)]; exact le_of_abs_le (abs_bell_le _)) (by positivity)
    · refine le_add_of_nonneg_of_le (e ▸ b.nonneg) ?_
      beta_reduce
      grw [← small, ← exp_add, h]
      exact exp_le_exp.2 (by nlinarith [two_le_pi, sq_nonneg ‖v‖]))
  have double : ∫ v, exp (-π * (‖v‖ / 2) ^ 2) ∂BallForms.gauss (blur c t) ≤ 2 ^ n * bellMass (blur c t) := by
    simpa [norm_smul, bellMass] using integral_gauss_le (blur_nonneg c t) (by fun_prop) (fun _ => (exp_pos _).le) (fun v => le_of_abs_le (abs_bell_le (‖v‖ / 2))) one_le_two
  grw [integral_add' i j, integral_const_mul, double, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at split
  obtain ⟨j, B, hB⟩ := c.exists_isBlurred s
  have zero : ∫ v, f v ∂BallForms.gauss (blur c t) ≤ c.mass M t (Test.cell f 0 1) := by
    rw [c.mass_apply, hB.measure_eq, blur, hB.ball_eq]
    refine le_trans ?_ (le_hasSum (BlurredBall.hasSum_integral _ _) 0 fun _ _ => mul_nonneg (exp_pos _).le (integral_nonneg fun v => ?_))
    · simp [BallForms.m, BallForms.quad, ← Pi.zero_def, Test.cell_apply, BlurredBall.frame]
    · simp only [Test.cell_apply _ _ one_ne_zero, e]
      split_ifs
      exacts [b.nonneg, le_rfl]
  linarith

variable (n) in
theorem shapeLE_of_cut : ∃ J, Pol J ∧ (∀ R, R ≤ J R) ∧ ∀ {N R τ t} {c : Chain n} {χ : AtomicBall n N → ℝ}, Cut R χ → N.size ≤ R → (c.ball N τ).ShapeLE R →
    t ∈ c.times N.mod → τ ≤ t → χ (c.ball N t) ≠ 0 → (c.ball N t).ShapeLE (J R) := by
  obtain ⟨C, hC⟩ := exists_shapeLE_of_density n
  refine ⟨_, pol_id.max ((pol_id.max (pol_id.pow n)).big.pow C), fun _ => le_sup_left, fun {N R τ t c χ} h l s m le ne => ShapeLE.mono ?_ le_sup_right⟩
  obtain ⟨a, b⟩ := max_le_iff.1 (le_big (max R (R ^ n)))
  exact hC N _ (two_le_big _) (l.trans a) c ⟨τ, c.isLowerSet_times _ le m, s.mono a⟩ t m
    (s.le_density.trans (mul_le_mul b (precedes m le).density_le (density_nonneg _) (big_pos _).le)) ((h.upper ne).trans a)

theorem bddAbove_shapes (s : 0 < c.z) (h : (c.ball N τ).ShapeLE R) : BddAbove {t | (c.ball N t).ShapeLE R} := by
  obtain ⟨r, l⟩ := exists_heightLE h.rank_eq
  obtain ⟨_, b, e⟩ := exists_heightLE_subset c N (max R (4 * max r (N.size ^ n * R ^ n) ^ (n + 4)))
  exact ⟨b, fun t a => (e ⟨mem_times_of_pos s _ _, (ShapeLE.mono a le_sup_left).heightLE
    ((blurLE_of_density ⟨τ, mem_times_of_pos s _ _, l.mono le_sup_left⟩ ((ShapeLE.density_le a le_rfl).trans le_sup_right)).mono le_sup_right)⟩).2⟩

variable (n) in
theorem half_sub_hodge : ∃ J J', Pol J ∧ Pol J' ∧ ∀ {M} [NeZero M] {R K} {c : Chain n} {χ : AtomicBall n (.sym M) → ℝ} {φ : 𝓢(Euc (Fin n), ℝ)},
    Cut R χ → (Window.sym M).size ≤ R → c ∈ OmegaStar (.sym M) R → (∀ u, |φ u| ≤ K) → (∀ u, φ u ≠ 0 → J R * ‖u‖ ≤ 1) →
    |half χ (Test.cell φ 0 M) c - hodge χ φ c| ≤ J' R * K * min c.z c.mirror.z := by
  obtain ⟨J, bJ, lJ, late⟩ := shapeLE_of_cut n
  obtain ⟨C, hC⟩ := narrow_le n
  obtain ⟨k, C', hC'⟩ := mass_le n
  obtain ⟨θ, lθ, hθ⟩ := exists_wide n
  have b := (Bounded.const (exp 4)).mul bJ
  refine ⟨_, _, (Bounded.const 2).mul (b.pow 2), ((b.big.pow C).mul (.const 2)).mul ((Bounded.const (1 + √n)).max ((Bounded.const 2).mul ((b.big.pow C').mul (.const (θ.seminorm k))))),
    fun {M _ R K c χ φ} h l ⟨t₀, m₀, s₀⟩ hK narrow => ?_⟩
  have K0 := (abs_nonneg _).trans (hK 0)
  have J0 : 0 < J R := by linarith [lJ R, s₀.one_le]
  have up := le_mul_of_one_le_left J0.le (one_le_exp zero_le_four)
  have l' := (l.trans (lJ R)).trans up
  have i := (c.inTube_iff (.sym M)).2 ⟨t₀, m₀, s₀.rank_eq⟩
  have d := Test.level_cell_dvd φ (zero_mem _) (dvd_refl M)
  have fit : (Window.sym M).Fits (Test.cell φ 0 M) := Window.fits_of_level d d
  have key {t a} (m : t ∈ c.times M) (s : (c.ball (.sym M) t).Spaced (exp 4 * J R)) (ha : a ≤ 0) := hC s l' ha hK fun u ne => by
    rw [← one_div, le_div_iff₀ (by positivity)]; linarith [narrow u ne]
  simp +contextual only [move_ball_eq, ← c.mass_eq_ball (.sym M) ((move_mem_times _).2 _) fit, Entry.q'_ball] at key
  rw [← ((h.hasHalf i fit).sub (h.hasHodge i φ)).2, show Test.cell φ 0 M 0 = φ 0 by simp [Test.cell_apply, NeZero.ne]]
  simp only [sub_self, zero_mul, sub_zero, ← mul_sub]
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [integral_eq_zero_of_ae (.of_forall fun t => ?_), s, min_eq_left c.mirror.z_nonneg, abs_zero, mul_zero]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => ?_)
    have m : t ∈ c.times M := mem_of_indicator_ne_zero ne
    have sp := (le_total t t₀).elim (fun a => (precedes m₀ a).spaced J0.le (s₀.mono (lJ R)).spaced) fun a => (late h l s₀ m a (by rwa [along_of_mem (N := .sym M) m] at ne)).spaced
    have := ge_of_tendsto (tendsto_exp_atBot.const_mul _ |>.const_mul _) ((eventually_le_atBot 0).mono fun a ha => by
      simpa only [s, zero_mul, add_zero] using key m (sp.mono up) ha)
    simpa using this
  have m := mem_times_of_pos s M
  obtain ⟨t₁, s₁, lt⟩ := exists_lt_of_lt_csSup (s := {t | (c.ball (.sym M) t).ShapeLE (J R)}) ⟨t₀, s₀.mono (lJ R)⟩ (sub_lt_self _ s)
  obtain ⟨τ, ⟨a₁, a₂⟩, flip⟩ := exists_good (c.mass_flip M) (t := t₁ + c.z) (τ := t₁ + 2 * c.z) (by linarith)
  have last {t} (h : (c.ball (.sym M) t).ShapeLE (J R)) : t < τ := by linarith [le_csSup (bddAbove_shapes s h) h]
  have sτ := shapeLE_exp_four_mul_of_time_le s s₁ (last s₁).le a₂.le
  have B0 := bellMass_nonneg (q := blur c τ)
  have P := big_pos (exp 4 * J R)
  refine (norm_integral_le_of_norm_le (G := ℝ) (((integral_peak s τ).1.const_mul (K * bellMass (blur c τ))).const_mul (big (exp 4 * J R) ^ C)) (.of_forall fun t => ?_)).trans ?_
  · rcases le_total t τ with a | a
    · grw [peak_of_le a, ← key (m τ) sτ.spaced (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 a) s.le), mul_div_cancel₀ _ s.ne', add_sub_cancel, norm_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (h.along_mem c t).1).trans_le (h.along_mem c t).2)
    · rw [along_of_mem (N := .sym M) (m t), of_not_not fun ne => (last (late h l s₀ (m t) ((last (s₀.mono (lJ R))).le.trans a) ne)).not_ge a, zero_mul, norm_zero]
      positivity
  have z' := c.mirror.z_nonneg
  have : bellMass (blur c τ) * c.z ≤ max (1 + √n) (2 * (big (exp 4 * J R) ^ C' * θ.seminorm k)) * min c.z c.mirror.z := by
    rcases min_choice c.z c.mirror.z with e | e <;> rw [e]
    · exact mul_le_mul_of_nonneg_right (le_max_of_le_left ((le_mul_of_one_le_left B0 (by simp)).trans (bellMass_le (blur_nonneg c τ)))) s.le
    have f : τ ∈ c.fullTimes M := ⟨m τ, t₁, last s₁, ShapeLE.rank_eq s₁⟩
    have p := meanMass_nonneg (c.ball (.sym M) τ)
    grw [← le_max_right, hθ s M τ, flip f, c.mirror.mass_eq_ball (.sym M) (c.flip_mem M f).1 (Window.fits_of_level (lθ.trans (one_dvd _)) (lθ.trans (one_dvd _))),
      le_of_abs_le ((le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans (hC' (shapeLE_flip_of_pos s sτ).spaced l' θ)), mirror_z_eq i (.sym M) τ]
    exact le_of_eq (by ring)
  rw [integral_const_mul, integral_const_mul, (integral_peak s τ).2]
  linear_combination big (exp 4 * J R) ^ C * 2 * K * this

end Grand.HodgeSignConclusion
