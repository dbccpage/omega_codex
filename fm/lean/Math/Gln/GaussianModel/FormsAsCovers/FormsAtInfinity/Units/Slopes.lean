import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SupportFromBelow

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real
open scoped ContDiff

variable {n : ℕ} {R ρ : ℝ} {x y : Point n} {φ β : Vec n → ℝ} {f g : ℕ → Point n → Point n → ℝ}

theorem _root_.FormsAsCovers.Infinity.BoundedLabel.mono (h : BoundedLabel R x) {S} (l : R ≤ S) : BoundedLabel S x := ⟨h.1.trans l, fun v => (h.2 v).trans (by gcongr)⟩

theorem _root_.FormsAsCovers.Infinity.BoundedLabel.address_le (h : BoundedLabel R x) (t) : ‖address x t‖ ≤ n * ‖atomVec t‖ * R := (norm_act_le _ x.1).trans (by grw [h.1])

variable [NeZero n]

theorem low_error (h : Reg (axis n) φ) (t : Atom n) {k : ℝ} (hk : |k| = 1) : Low R fun M x y => k * (cellGreen M t (fun v => φ (v + -address x t)) y -
    mainTerm t (fun v => φ (v + -address x t)) y - late M (axis n) t (fun v => φ (v + -address x t)) y) := by
  obtain ⟨S, s1, s2, s3⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop (n + 1 : ℝ)).and (eventually_ge_atTop (n * ‖atomVec t‖ * R)))).exists
  refine .of_jet (.fst ℝ _ _) 1 (fun x y => (norm_disp_sq_le_gap x y).trans_eq (one_mul _).symm) fun ε e => ?_
  filter_upwards [tendsto_level.eventually (jet_error h (lt_of_lt_of_le (by positivity) s2) t e)] with b j
  exact ((j (-address b.x t) b.x (Y := {y // Normal R b.ρ y}) (·.1) (by rw [norm_neg]; exact (b.normal.label.address_le t).trans s3) (b.normal.label.mono s1)
    fun y => ⟨y.2.tame, y.2.label.mono s1, norm_mem y.2.upper.len_eq s2⟩).const_mul k).mono (by rw [hk, one_mul])

theorem Scene.axis_term_basePoint_eq_zero (b : Scene n R) (t φ) : late b.M (axis n) t φ b.x = 0 := by simp [late, largeTimes, b.centred, (exp_pos _).not_gt]

@[simp] theorem sine_axis : sine (axis n) = 0 := le_antisymm (by simpa using sine_le (axis n)) (sine_nonneg _)

theorem low_zero (h : Reg (axis n) β) : Combo (fun M _ => cellGreen M 0 β) (β 0) ∧ Low R fun M _ y => -pole β 0 y.2.1 - late M (axis n) 0 β y + cellGreen M 0 β y :=
  ⟨by simpa using Combo.cell 0 h, (low_error h 0 abs_one).congr fun _ _ _ => by simp [mainTerm]; ring⟩

theorem low_squeeze (h : Reg (axis n) β) (pos : Positive β) {η} (ne : η ≠ 0) : ∃ u, Combo u (β 0) ∧ Low R fun M x y => -pole β 0 (squeeze η y.2.1) + u M x y := by
  obtain ⟨a, b⟩ := low_zero (R := R) (h.comp (squeezeEquiv ne) (squeeze_axis η))
  simp only [pole_comp, map_zero] at a b
  exact ⟨_, a, b.mono (.of_forall fun b => ⟨by simp [b.axis_term_basePoint_eq_zero, squeezeEquiv_apply], fun y _ => by rw [squeezeEquiv_apply]; linarith [(pos.comp (squeezeEquiv ne)).late b.M (axis n) y]⟩)⟩

theorem exists_sigma (R : ℝ) : ∃ u, Combo u 1 ∧ Low (n := n) R fun M x y => -(sine y.2.1 / 4) + u M x y := by
  obtain ⟨φ, r, -⟩ := exists_regular (axis_ne (n := n)) (order n + 1) (contDiff_const (c := 0)) 0
  obtain ⟨β, r, pos, z, -⟩ := eventually_abs_le_norm_sq_mul axis_ne r
  obtain ⟨η, ne, le⟩ := pole_gap r.eight z
  obtain ⟨u, a, b⟩ := low_squeeze (R := R) r pos ne
  obtain ⟨v, c, d⟩ := low_squeeze (R := R) r pos (neg_ne_zero.2 ne)
  refine ⟨_, by convert Combo.zero.add (2 * β 0)⁻¹ (a.add 1 c) using 1; field_simp; ring, ?_⟩
  have : Low R fun M x y => -(β 0 / 2 * sine y.2.1) + (u M x y + v M x y) := ((b.add d).add (.const (2 * pole β 0 (axis n)))).mono
    (.of_forall fun b => ⟨by simp [b.centred]; ring, fun y h => by linarith [le _ h.upper]⟩)
  exact (this.const_mul (k := (2 * β 0)⁻¹) (by positivity)).congr fun _ _ _ => by field_simp; ring

theorem isTouchedByUnit_sine : IsTouchedByUnit (n := n) R fun _ _ y => -sine y.2.1 :=
  have ⟨u, a, b⟩ := exists_sigma (n := n) R
  (IsTouchedByUnit.const_mul (f := fun _ _ y => -(sine y.2.1 / 4)) zero_le_four ⟨u, 1, a, b⟩).congr fun _ _ _ => by ring

theorem slopeRemoval_late (h : Reg (axis n) β) (pos : Positive β) : IsTouchedByUnit R fun M _ y => -late M (axis n) 0 β y := by
  obtain ⟨C, c, le⟩ := pole_even h.eight
  obtain ⟨u, a, b⟩ := low_squeeze (R := R) h pos (η := -1) (by simp)
  have p1 : IsTouchedByUnit R fun M _ y => -pole β 0 y.2.1 - late M (axis n) 0 β y := ⟨_, _, low_zero h⟩
  have p2 : IsTouchedByUnit R fun _ _ y => -pole β 0 (squeeze (-1) y.2.1) := ⟨_, _, a, b⟩
  exact ((p1.add p2).add (isTouchedByUnit_sine.const_mul c.le)).mono (2 * pole β 0 (axis n)) (.of_forall fun b => ⟨by simp [b.centred]; ring, fun y h => by linarith [le _ h.upper]⟩)

theorem isTouchedByUnit_mainTerm (h : Regular (axis n) (order n + 1) φ) (t) : IsTouchedByUnit R fun _ x y => mainTerm t (fun v => φ (v + -address x t)) y := by
  obtain ⟨β, r, pos, -, le⟩ := eventually_abs_le_norm_sq_mul axis_ne h
  have : IsTouchedByUnit R fun M x y => mainTerm t (fun v => φ (v + -address x t)) y + late M (axis n) t (fun v => φ (v + -address x t)) y :=
    ⟨_, _, Combo.zero.add (-1) (.cell t h.pred), (low_error h.pred t (k := -1) (by simp)).congr fun _ _ _ => by ring⟩
  refine this.near (u := fun M _ y => late M (axis n) 0 β y + sine y.2.1) (((slopeRemoval_late r pos).add isTouchedByUnit_sine).congr fun _ _ _ => by ring) (fun b => by simp [b.axis_term_basePoint_eq_zero, b.centred]) 0 ?_
  filter_upwards [tendsto_level.eventually (le (max R 1) (by simp) 1 one_pos)] with b le y hy
  rw [sub_zero, sub_add_cancel_left, abs_neg]
  refine (le _ _ _ hy.tame (hy.label.mono (by simp))).trans ?_
  nlinarith [hy.upper.le_sine, hy.upper.sine_le, pos.late b.M (axis n) y]

theorem isTouchedByUnit_label : IsTouchedByUnit (n := n) R fun _ x y => -‖y.1 - x.1‖ ^ 2 := by
  refine (Low.of_near (W := ℝ) 0 1 fun ε e => ?_).isTouchedByUnit_of_low
  filter_upwards [eventually_lam (tendsto_abs_atBot_atTop.eventually_ge_atTop ε⁻¹)] with b l
  refine ⟨0, 0, by simpa using e.le, by simpa using e.le, fun y h => ?_⟩
  suffices ‖y.1 - b.x.1‖ ^ 2 ≤ ε * gap b.x y by simpa
  refine (le_sqrt (norm_nonneg _) (mul_nonneg e.le (gap_nonneg _ _))).1 ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun k => le_sqrt_of_sq_le ?_)
  have : ‖(y.1 - b.x.1) i k‖ ≤ ‖off (k, k, true) b.x y‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [off_eq]; change _ ≤ ‖(y.1 - b.x.1) i ⬝ᵥ _‖
    rw [dotProduct_atomVec_probe]; simp only [ite_true, mul_one, ← two_mul, norm_mul, Complex.norm_two]; linarith [norm_nonneg ((y.1 - b.x.1) i k)]
  rw [← inv_mul_le_iff₀ e]; grw [this, l (k, k, true) y h, ← atomGap_le (k, k, true)]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (bregmanDivergence_nonneg _ _ _))

theorem IsTouchedByUnit.smooth (h : IsTouchedByUnit R f) (j : Probe n) (c : ℝ) {C : ℝ} (z : 0 ≤ C)
    (e : ∀ (b : Scene n R) y, Normal R b.ρ y → |g b.M b.x y - f b.M b.x y - c| ≤ C * (‖off j b.x y‖ ^ 2 + ‖y.2.1 - axis n‖ ^ 2)) : IsTouchedByUnit R g :=
  h.near (u := fun _ x y => C * ((n * ‖atomVec (probe n j)‖ * ‖y.1 - x.1‖) ^ 2 + sine y.2.1))
    ((((isTouchedByUnit_label.const_mul (sq_nonneg (n * ‖atomVec (probe n j)‖))).add isTouchedByUnit_sine).const_mul z).congr fun _ _ _ => by ring) (fun b => by simp [b.centred]) c
    (.of_forall fun b y h => (e b y h).trans (by grw [h.upper.le_sine, off_eq, norm_act_le]))

theorem isTouchedByUnit_pole_sub (h : Regular (axis n) (order n + 1) φ) (j) : IsTouchedByUnit R fun _ x y => pole φ (off j x y) y.2.1 - φ (off j x y) * (euler₀ + lam j y) := by
  obtain ⟨C, c, jet⟩ := jet_rest (R := n + 1) (Regular.eight h.pred) axis_ne (by positivity)
  have : Low R fun _ x y => rest φ (off j x y) y.2.1 (root j y) := by
    refine .of_jet (W := Displacement₂ n × ℝ) ⟨⟨fun z => (z.1, (z.2.2 j).1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 (fun x y => ?_) fun ε e => ?_
    · rw [one_mul]
      refine (le_sqrt (norm_nonneg _) (gap_nonneg _ _)).1 (norm_prod_le_iff.2 ⟨le_sqrt_of_sq_le (norm_disp_sq_le_gap x y), abs_le_sqrt (le_trans ?_ (atomGap_le j x y))⟩)
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (bregmanDivergence_nonneg _ _ _)) (by positivity)
    let L : Displacement₂ n × ℝ →ₗ[ℝ] (Vec n × Vec n) × ℝ := ((act (atomVec (probe n j))).prodMap (.fst ℝ _ _)).prodMap .id
    obtain ⟨K, k, hK⟩ : ∃ K ≥ 1, ∀ v, ‖L v‖ ≤ K * ‖v‖ := ⟨_, le_max_left 1 _, L.toContinuousLinearMap.le_of_opNorm_le (le_max_right _ _)⟩
    have e' : 0 < ε / C / K ^ 2 := by positivity
    filter_upwards [eventually_root e'] with b l
    have j1 := jet _ e' 0 (root j b.x) (Y := {y : Point n // Normal R b.ρ y}) (fun y => (off j b.x y.1, y.1.2.1)) (fun y => root j y.1) (fun y => norm_mem y.2.upper.len_eq le_rfl) (l j _ b.normal)
      fun y => l j _ y.2
    have j2 := (j1.comp (δ := fun y => (displacement₃ (axis n) b.x y.1, root j y.1 - root j b.x)) L k hK fun y => by simp [L, displacement₃, off_eq]).mono (D := ε) (le_of_eq (by field_simp))
    dsimp only at j2
    exact j2
  refine ((isTouchedByUnit_mainTerm h (probe n j)).add this.isTouchedByUnit_of_low).congr fun b y k => ?_
  rw [mainTerm, if_neg (probe_ne_zero j), newton_shift, (newton_eq h.bump _ k.tame.p_ne (k.pos j)).2, root, k.lam_eq, ← sub_eq_add_neg, off, sub_add_cancel]

def LinearFunctionalsControlled (R : ℝ) {W : Type} [AddCommGroup W] [Module ℝ W] (F : Point n → Point n → W) : Prop := ∀ ℓ : W →ₗ[ℝ] ℝ, IsTouchedByUnit R fun _ x y => ℓ (F x y)

theorem slope_touched_of_dual_separating {F : Point n → Point n → Vec n} (h : ∀ e, (∀ ℓ : Vec n →ₗ[ℝ] ℝ, (∀ k, IsTouchedByUnit R fun _ x y => k * ℓ (F x y)) → ℓ e = 0) → e = 0) : LinearFunctionalsControlled R F := by
  let T : Submodule ℝ (Module.Dual ℝ (Vec n)) := ⟨⟨⟨{ℓ | ∀ k, IsTouchedByUnit R fun _ x y => k * ℓ (F x y)}, fun a b k => by simpa [mul_add] using (a k).add (b k)⟩,
    fun k => by simpa using (Low.const 0).isTouchedByUnit_of_low⟩, fun c ℓ a k => by simpa [mul_assoc] using a (k * c)⟩
  have : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), Submodule.dualAnnihilator_eq_top_iff, Submodule.eq_bot_iff]
    exact fun e m => h e ((Submodule.mem_dualCoannihilator e).1 m)
  exact fun ℓ => by simpa using (this.ge trivial : ℓ ∈ T) 1

theorem exists_off_le (R : ℝ) (j : Probe n) : ∃ S, ∀ (b : Scene n R) y, Normal R b.ρ y → ‖off j b.x y‖ ≤ S :=
  ⟨_, fun b _ h => norm_sub_le_of_le (h.label.address_le _) (b.normal.label.address_le _)⟩

theorem slope_touched_sub_axis : LinearFunctionalsControlled R fun _ y => y.2.1 - axis n := slope_touched_of_dual_separating fun e h => by
  obtain ⟨φ, r, one⟩ := exists_regular (axis_ne (n := n)) (order n + 1) (contDiff_const (c := 1)) 0
  have key {φ} (r : Regular (axis n) (order n + 1) φ) : ∃ ℓ : Vec n →L[ℝ] ℝ, HasFDerivAt (pole φ 0) ℓ (axis n) ∧ ℓ e = 0 := by
    obtain ⟨ℓ, d, C, c, le⟩ := exists_slope (Regular.eight r.pred) len_axis 0
    refine ⟨ℓ.comp (.inr ℝ _ _), by simpa only [Function.comp_def] using d.comp (axis n) (hasFDerivAt_prodMk_right 0 _), h (ℓ.comp (.inr ℝ _ _)).toLinearMap fun k =>
      (isTouchedByUnit_mainTerm (r.const_mul k) 0).smooth default (-(k * pole φ 0 (axis n))) (mul_nonneg (abs_nonneg k) c) fun b y hy => ?_⟩
    refine (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le 0 _ hy.upper.len_eq) (abs_nonneg k))).trans (by rw [mul_assoc]; gcongr; simp)
    rw [← abs_mul, ← abs_neg]; congr 1; simp [mainTerm, pole_const_mul, -map_sub]; ring
  have first (m : ℂ →L[ℝ] ℝ) : m (e 0) = 0 := h (m.toLinearMap ∘ₗ .proj 0) fun k => (Low.const 0).isTouchedByUnit_of_low.smooth default 0 (C := |k| * ‖m‖ * n) (by positivity) fun b y hy => by
    rw [sub_zero, sub_zero, abs_mul, mul_assoc, mul_assoc]; gcongr
    refine m.le_opNorm_of_le (le_trans (by simpa using hy.upper.first_le) ((sine_le y.2.1).trans (by gcongr; simp)))
  ext i
  obtain rfl | ne := eq_or_ne i 0
  · exact Complex.ext (first Complex.reCLM) (first Complex.imCLM)
  by_contra z
  let B : Vec n ≃ₗ[ℂ] Vec n := .transvection (f := (e i)⁻¹ • .proj i) (v := axis n) (by simp [axis, ne])
  have b1 : B (axis n) = axis n := by simp [B, LinearMap.transvection.apply, axis, ne]
  have b2 : B e = e + axis n := by simp [B, LinearMap.transvection.apply, inv_mul_cancel₀ z]
  obtain ⟨ℓ, d, k⟩ := key r
  obtain ⟨ℓ', d', k'⟩ := key (r.comp B b1)
  let B' := (B.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  rw [show pole (fun v => φ (B v)) 0 = pole φ 0 ∘ B' from funext fun q => by rw [pole_comp, map_zero]; rfl] at d'
  obtain rfl := d'.unique (HasFDerivAt.comp (g' := ℓ) (axis n) (by rwa [show B' (axis n) = _ from b1]) B'.hasFDerivAt)
  change ℓ (B e) = 0 at k'
  rw [b2, map_add, k, zero_add] at k'
  have := d.comp_hasDerivAt_of_eq 0 ((hasDerivAt_exp 0).smul_const (axis n)) (by simp)
  rw [show pole φ 0 ∘ (exp · • axis n) = (pole φ 0 (axis n) - ·) from funext fun s => by
    rw [Function.comp, ← Complex.coe_smul, pole_smul r.bump _ axis_ne (by simp), one 0 (by simp)]; simp] at this
  simpa [k'] using this.unique ((hasDerivAt_id 0).const_sub _)

theorem slope_touched_off_probe (j : Probe n) : LinearFunctionalsControlled R (off j) := slope_touched_of_dual_separating fun e h => by
  obtain ⟨φ, r, fr⟩ := exists_pole_ne (axis_ne (n := n)) (order n + 1)
  obtain ⟨S, hS⟩ := exists_off_le R j
  obtain ⟨T, -, hT⟩ := r.bump.exists_radius
  obtain ⟨v, ne, far⟩ := (fr.and_eventually (tendsto_norm_cobounded_atTop.eventually_gt_atTop (S + T))).exists
  have key (v) (far : S + T < ‖v‖) : ∃ ℓ : Vec n →L[ℝ] ℝ, HasFDerivAt (pole φ · (axis n)) ℓ v ∧ ℓ e = 0 := by
    obtain ⟨ℓ, d, C, c, le⟩ := exists_slope (Regular.eight r.pred) len_axis v
    refine ⟨ℓ.comp (.inl ℝ _ _), by have := HasFDerivAt.comp (f := fun e : Vec n => (e, axis n)) v d (hasFDerivAt_prodMk_left (𝕜 := ℝ) v (axis n)); simpa only [Function.comp_def] using this, h (ℓ.comp (.inl ℝ _ _)).toLinearMap fun k =>
      ((isTouchedByUnit_pole_sub ((r.shift v).const_mul k) j).add (slope_touched_sub_axis (-k • (ℓ.comp (.inr ℝ _ _)).toLinearMap))).smooth j (-(k * pole φ v (axis n))) (mul_nonneg (abs_nonneg k) c) fun b y hy => ?_⟩
    refine (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (le (off j b.x y) _ hy.upper.len_eq) (abs_nonneg k))).trans_eq (mul_assoc _ _ _).symm
    have : φ (off j b.x y + v) = 0 := by by_contra z; linarith [hT _ z, hS b y hy, norm_le_add_norm_add' (off j b.x y) v]
    rw [← abs_mul, ← abs_neg, ← ℓ.comp_inl_add_comp_inr, pole_const_mul, pole_shift]; congr 1; simp [this, -map_sub]; ring
  by_contra z
  obtain ⟨c, c0, ray⟩ : ∃ c ≠ (0 : ℝ), ∀ s ≥ (0 : ℝ), S + T < ‖v + (s * c) • e‖ := by
    by_contra! no
    obtain ⟨s, s0, a⟩ := no (-1) (by simp); obtain ⟨t, t0, b⟩ := no 1 (by simp)
    have := (((convex_closedBall (0 : Vec n) (S + T)).translate_preimage_right v).linear_preimage (.toSpanSingleton ℝ _ e)).ordConnected.out
      (x := s * -1) (mem_closedBall_zero_iff.2 a) (y := t * 1) (mem_closedBall_zero_iff.2 b) (a := 0) ⟨by linarith, by linarith⟩
    exact far.not_ge (by simpa using this)
  have d (s) (l : 0 ≤ s) : HasDerivAt (fun s => pole φ (v + (s * c) • e) (axis n)) 0 s := by
    obtain ⟨ℓ, d, k⟩ := key _ (ray s l)
    simpa [k, Function.comp_def] using d.comp_hasDerivAt s ((((hasDerivAt_id s).mul_const c).smul_const e).const_add v)
  refine ne (tendsto_nhds_unique (l := atTop) (f := (pole φ · (axis n)) ∘ fun s => v + (s * c) • e) (tendsto_atTop_of_eventually_const (i₀ := 0) fun s l => ?_)
    ((tendsto_pole r.bump axis_ne).comp ((tendsto_const_add_cobounded v).comp ?_)))
  · simpa using constant_of_has_deriv_right_zero (a := 0) (b := s) (fun s l => (d s l.1).continuousAt.continuousWithinAt) (fun s l => (d s l.1).hasDerivWithinAt) s ⟨l, le_rfl⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]; simp only [norm_smul, norm_mul]
    exact (tendsto_norm_atTop_atTop.atTop_mul_const (norm_pos_iff.2 c0)).atTop_mul_const (norm_pos_iff.2 z)

theorem isTouchedByUnit_lam_mul {ψ : Vec n → ℝ} (h : ContDiff ℝ ∞ ψ) (j) : IsTouchedByUnit R fun _ x y => lam j y * ψ (off j x y) := by
  obtain ⟨S, hS⟩ := exists_off_le R j
  obtain ⟨φ, r, eq⟩ := exists_regular (axis_ne (n := n)) (order n + 1) h.neg S
  obtain ⟨C, j1⟩ := jet_pole (R := n + 1) (Regular.eight r.pred) axis_ne (by positivity)
  obtain ⟨D, -, j2⟩ := jet_bump r.bump (axis n)
  obtain ⟨c, ℓ, z, -, le⟩ := (j1 0 (Y := {z : Vec n × Vec n // len z.2 = 1}) (·.1) fun z => norm_mem z.2 le_rfl).sub ((j2 0 (Y := {z : Vec n × Vec n // len z.2 = 1}) (·.1)).const_mul euler₀)
  have z := (abs_nonneg _).trans z
  refine (((isTouchedByUnit_pole_sub r j).add (slope_touched_off_probe j (-(ℓ.comp (.inl ℝ _ _)).toLinearMap))).add (slope_touched_sub_axis (-(ℓ.comp (.inr ℝ _ _)).toLinearMap))).smooth j (-c) z fun b y hy => ?_
  have := (le ⟨(off j b.x y, y.2.1), hy.upper.len_eq⟩).2
  simp only [Prod.mk_sub_mk, sub_zero] at this
  refine (le_of_eq_of_le ?_ this).trans (mul_le_mul_of_nonneg_left ?_ z)
  · rw [← abs_neg, ← ℓ.comp_inl_add_comp_inr]; congr 1; simp [eq _ (hS b y hy), -map_sub]; ring
  · rw [Prod.norm_mk]; obtain e | e := max_choice ‖off j b.x y‖ ‖y.2.1 - axis n‖ <;> simp [e]

end FormsAsCovers.Infinity.Unit
