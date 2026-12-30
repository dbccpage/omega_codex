import Gln.GaussianModel.AllRanks.EntryTimes.Main

noncomputable section

namespace Grand.Entry.Probe

open MeasureTheory Filter Topology 𝔸 Set Real
open Matrix hiding vec
open BallForms (gauss)

variable {n j : ℕ} {c : Chain n} {b : BlurredBall n j}

theorem sparse (p : 0 < c.z) : ∃ ν, Sparse c ν := by
  obtain ⟨A⟩ : Nonempty (Atoms c (.int 1)) := inferInstance
  obtain ⟨L⟩ := A.nonempty_lift p
  obtain ⟨τ, sp, m⟩ : ∃ τ, spread c τ ≤ 1 ∧ A.Misses τ (2 * 1) 0 :=
    ⟨_, ((A.le_stop one_pos).1 (min_le_left ..)).2.1, ((A.le_stop (by simp)).1 (min_le_right (A.stop 1) _)).2.2⟩
  have ap : L.Apart τ 1 1 1 := by simpa using L.apart m one_ne_zero
  obtain ⟨C, hC, H⟩ := exists_tail n
  obtain ⟨f, even, -, int, -, -, cos⟩ := exists_excess (Euc (Fin n))
  have b₁ := isBump_round (E := Euc (Fin n)) one_pos
  have b₂ := isBump_round (E := Euc (Fin n)) two_pos
  have int' : ∫ x, bump f 1 0 x = 0 := by simp [bump_zero, Test.integral_cell, int]
  have pos (ξ) : 0 ≤ Test.mirror (bump f 1 0) ξ := by
    rw [mirror_cell even]
    exact mul_nonneg (by positivity) (by split_ifs; exacts [(cos _).1, le_rfl])
  have pos' (ξ) : 0 ≤ Test.mirror (bump (round _ 2) 2 0 + bump f 1 0 - bump (round _ 1) 1 0) ξ := by
    have := (cos ((-2 * π) • innerSL ℝ (real ξ))).2
    have := b₂.definite ((-2 * π) • innerSL ℝ (real ξ))
    simp only [map_add, map_sub, Test.add_apply, Test.sub_apply, mirror_cell even, mirror_cell b₁.even, mirror_cell b₂.even]
    by_cases m : finite ξ ∈ lattice (Fin n) ((1 : ℕ) : ℚ)⁻¹
    · simp only [ite_eq_left m, ite_eq_left (lattice_inv_le (one_dvd 2) two_ne_zero m)]
      simp only [finrank_euclideanSpace_fin, Nat.cast_one, one_pow, inv_one, Nat.cast_ofNat] at *
      linarith
    · simp only [ite_eq_right m, add_sub_cancel_right]
      positivity
  have hl : 0 < c.z * log 2 := by positivity
  obtain ⟨_, -, S⟩ := exists_sparse n
  refine ⟨_, S L.toBlurred (le_max_left 1 (((∫ r in Ioi τ, c.mass 1 r (bump f 1 0)) / (c.z * log 2) + C + 1) * 2 ^ n)) fun r => le_max_of_le_right ?_⟩
  rw [← div_le_iff₀ (by positivity), ← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hl]
  refine le_integral_of_growth (m := fun r => c.mass 1 r (bump (round _ 1) 1 0)) (r₀ := r) hl ?_ (c.integrableOn_Ioi 1 τ int')
    (fun r => c.mass_nonneg_of_mirror 1 r pos) hC.le (fun r l => ?_) (fun r => ?_) fun s l => ?_
  · simpa [b₁.zero] using c.integrableOn_Iic 1 (τ := r) (by simp [c.times_of_z_pos 1 p]) (bump (round _ 1) 1 0)
  · have : |c.mass 1 r (bump (round _ 1) 1 0) - ∫ v, round _ 1 v ∂gauss (blur c r)| ≤ C * exp ((r - τ) / c.z) := by
      simpa using H L.toBlurred {0} one_pos (b₁.lives 1 0) sp ap le_rfl (fun t m => ap t (by simpa using m)) l
    grw [exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) p.le)] at this
    linarith [le_of_abs_le this, b₁.mean_le_one (fun v => v) (blur c r)]
  · simpa [mass_double p] using c.mass_nonneg_of_mirror 1 r pos'
  · exact (div_le_iff₀' (by positivity)).2 (L.mass_le (b₁.bump_nonneg 0) l.1.le l.2)

abbrev model (h : c.IsSmoothedChain b) : Blurred c where
  j := j
  le := b.rank_le
  z_pos := h.z_pos
  atom := (AddMonoidHom.mk' (fun t : Fin j → ℚ => vec (b.pos fun i => t i) (b.fin t)) fun s t => by
    rw [← vec_add, ← map_add, ← map_add]; congr; ext; simp).toRatLinearMap
  root := (Entry.exists_root b.toBallForms).choose.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _
  mem_lattice := b.fin_mem_lattice
  mem_core := h.atom_mem_core
  hasSum' r φ := by
    rw [c.mass_apply, h.measure_eq]
    refine ((b.flow (r / c.z)).hasSum_integral φ).congr_fun fun t => ?_
    change exp (-π * (exp (-r / c.z) * ‖(Entry.exists_root b.toBallForms).choose fun i => t i‖) ^ 2) * ∫ v, φ (vec (b.pos fun i => t i) (b.fin t) + vec v 0) ∂gauss (blur c r) =
      exp (-π * (b.flow (r / c.z)).quad fun i => t i) * ∫ v, φ (vec (b.pos (fun i => t i) + v) (b.fin t)) ∂gauss (exp (2 * (r / c.z)) • b.q')
    rw [mul_pow, ← (Entry.exists_root b.toBallForms).choose_spec]
    simp only [← vec_add, add_zero, blur_of_blurred h, Chain.SmoothedBallAction.quad_flow, ← exp_nat_mul]
    ring_nf

theorem atom_model (h : c.IsSmoothedChain b) (t : Fin j → ℚ) : (model h).atom t = vec (b.pos fun i => t i) (b.fin t) := rfl

theorem size_model (h : c.IsSmoothedChain b) (τ) (t : Fin j → ℚ) : (model h).size τ t = exp (-τ / c.z) * √(b.quad fun i => t i) := by
  rw [(Entry.exists_root b.toBallForms).choose_spec, sqrt_sq (norm_nonneg _)]; rfl

variable (b) in
theorem finite_short {d : ℚ} (z : d ≠ 0) (R S : ℝ) :
    {t : Fin j → ℚ | b.fin t ∈ lattice _ d ∧ (b.quad fun i => t i) ≤ R ∧ ‖b.pos fun i => t i‖ ≤ S}.Finite := by
  obtain ⟨C, p, H⟩ := b.exists_sq_le
  refine ((isCompact_closedBall (0 : Fin j → ℤ) (√(C * (R + S ^ 2)) / |(d : ℝ)|)).finite_of_discrete.image fun m i => d * m i).subset ?_
  rintro t ⟨mem, q, r⟩
  have l : ‖fun i => (t i : ℝ)‖ ≤ √(C * (R + S ^ 2)) := le_sqrt_of_sq_le (by grw [H, q, r])
  obtain ⟨m, rfl⟩ := b.fin_mem_lattice.1 mem
  refine ⟨m, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_div_iff₀' (by positivity)).2 ?_), rfl⟩
  simpa only [Int.norm_eq_abs, Rat.cast_mul, Rat.cast_intCast, norm_eq_abs, abs_mul] using (norm_le_pi_norm _ i).trans l

theorem eventually_far (h : c.IsSmoothedChain b) (τ w k u y) : ∀ᶠ M in divisible, ∀ t, b.fin t ≠ y → (model h).Far τ M w k (vec u y) t := by
  obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice y)).exists
  have off (t : Fin j → ℚ) : ∀ᶠ M : ℕ in divisible, b.fin t ≠ y → b.fin t - y ∉ lattice _ M := eventually_imp_distrib_left.2 fun ne =>
    (eventually_lattice_subset (compl_singleton_mem_nhds (sub_ne_zero.2 ne).symm)).mono fun M l m => l _ m rfl
  filter_upwards [(finite_short b (d := (D : ℚ)⁻¹) (by simpa) ((k / exp (-τ / c.z)) ^ 2) (k * (2 * w) + ‖u‖)).eventually_all.2 fun t _ => off t] with M H t ne m
  by_contra! l
  rw [size_model, ← lt_div_iff₀' (exp_pos _)] at l
  simp only [atom_model h, real_vec, finite_vec] at l m
  exact H t ⟨by simpa using add_mem (one_le_lattice z (lattice_le_one m)) i, (sqrt_le_iff.1 l.1.le).2,
    by linarith [l.2, norm_le_insert' (b.pos fun i => t i) u]⟩ ne m

variable (c) in
def unit (w : ℝ) (u : Euc (Fin n)) (y : Fin n → 𝔸f) (M : ℕ) : ℝ := c.G (gap (round _ w) M (vec u y))

variable (c) in
def Low (w K : ℝ) (y : Fin n → 𝔸f) (u : Euc (Fin n)) : Prop := ∀ ε > 0, ∀ᶠ M in divisible, unit c w u y M ≤ K + ε

theorem eventually_near (h : c.IsSmoothedChain b) (K) : ∀ᶠ w in atTop, ∀ u y, Low c w K y u → ∃ t, b.fin t = y ∧ ‖b.pos (fun i => t i) - u‖ < 2 * w := by
  obtain ⟨C, -, H⟩ := exists_le_G_round n
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (spread c (K + 2 + C * c.z))] with w p sp u y l
  by_contra! no
  obtain ⟨M, z, l, ap, far⟩ := (divisible_ne_zero.and <| (l 1 one_pos).and <|
    (eventually_far h (K + 2 + C * c.z) w 1 0 0).and (eventually_far h (K + 2 + C * c.z) w 1 u y)).exists
  have : NeZero M := ⟨z⟩
  have : _ ≤ unit c w u y M := H (model h) p sp (fun t ne => ap t ((map_ne_zero_iff _ b.injective_fin).2 ne)) fun t =>
    (eq_or_ne (b.fin t) y).elim (fun e _ => .inr ((one_mul _).trans_le (no t e))) (far t)
  linarith

theorem eventually_exact (h : c.IsSmoothedChain b) {t : Fin j → ℚ} {τ} (e : √(b.quad fun i => t i) = exp (τ / c.z)) : ∀ᶠ w in atTop,
    Tendsto (unit c w (b.pos fun i => t i) (b.fin t)) divisible (𝓝 (single c w τ)) ∧
    ∀ K v, ‖v‖ ≤ 2 * w → Low c w K (b.fin t) (b.pos (fun i => t i) + v) → Low c w K (b.fin t) (b.pos (fun i => t i) - v) := by
  obtain ⟨C, -, H⟩ := exists_exact n
  obtain ⟨ν, S⟩ := sparse h.z_pos
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (spread c τ)] with w w1 sp
  have key {ε} (p : 0 < ε) : ∀ᶠ M in divisible, unit c w (b.pos fun i => t i) (b.fin t) M ≤ single c w τ + ε ∧ ∀ v, ‖v‖ ≤ 2 * w →
      max (unit c w (b.pos (fun i => t i) - v) (b.fin t) M) (single c w τ) ≤ unit c w (b.pos (fun i => t i) + v) (b.fin t) M + ε := by
    obtain ⟨k, z, wk, l⟩ := ((eventually_ne_atTop 0).and <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * w)).and <|
      (((tendsto_const_div_atTop_nhds_zero_nat w).const_mul C).mul_const (ν * c.z)).eventually_le_const (u := ε) (by simpa)).exists
    filter_upwards [divisible_ne_zero, divisible_dvd z, eventually_far h τ w k 0 0] with M z dv ap
    have : NeZero M := ⟨z⟩
    have := H (model h) (M := M) (t := t) S w1 wk (mod_cast Nat.le_of_dvd (NeZero.pos M) dv) sp (fun t ne => ap t ((map_ne_zero_iff _ b.injective_fin).2 ne))
      (by rw [size_model, e, ← exp_add]; simp [neg_div])
    simp only [atom_model h, ← vec_add, add_zero, ← sub_eq_add_neg] at this
    exact ⟨this.1.trans (by grw [l]), fun v m => (this.2 v m).trans (by grw [l]; rfl)⟩
  refine ⟨Metric.tendsto_nhds.2 fun ε p => (key (half_pos p)).mono fun M k => ?_, fun K v m l ε p => ?_⟩
  · have := le_of_max_le_right (k.2 0 (by simp; linarith))
    rw [add_zero] at this
    exact abs_sub_lt_iff.2 ⟨by linarith [k.1], by linarith⟩
  · filter_upwards [key (half_pos p), l _ (half_pos p)] with M k l
    linarith [le_of_max_le_left (k.2 v m)]

theorem eventually_blur (p : 0 < c.z) : ∀ᶠ τ in atBot, ∀ ξ : Euc (Fin n), ‖ξ‖ = 1 →
    Tendsto (fun R : ℝ => slabConst R⁻¹ ξ * exp (2 * max (τ - across c (.int 1) R⁻¹ ξ) 0 / c.z)) atTop (𝓝 (ξ ⬝ᵥ blur c τ *ᵥ ξ)) := by
  obtain ⟨A⟩ : Nonempty (Atoms c (.int 1)) := inferInstance
  obtain ⟨C, -, H⟩ := exists_blur_sub_le n
  obtain ⟨ν, S⟩ := sparse p
  filter_upwards [eventually_le_atBot (A.stop 2)] with τ l ξ u
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_id.const_div_atTop (C * (1 + spread c τ ^ 2))))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop C, eventually_ge_atTop ν, eventually_ge_atTop (spread c τ)] with R o a s sp
  exact (dist_comm ..).trans_le (H A u (by positivity) (mul_inv_le_one_of_le₀ a (by positivity)) p (S.mono (by rw [inv_inv]; nlinarith)) (by simpa)
    ((A.le_stop two_pos).1 l).2.2)

end Grand.Entry.Probe
