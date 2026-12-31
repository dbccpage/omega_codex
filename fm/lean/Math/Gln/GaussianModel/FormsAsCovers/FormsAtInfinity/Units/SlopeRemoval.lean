import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Slopes

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R ρ : ℝ} {x y : Point n} {f : ℕ → Point n → Point n → ℝ}

theorem low_root (j : Probe n) (k : ℝ) : Low R fun _ x y => k * (root j y - root j x - bregmanDivergence j x y) := by
  refine .of_near (W := ℝ) ⟨⟨fun z => (z.2.2 j).2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 0 fun ε e => ?_
  have t0 : Tendsto (fun l : ℝ => l / 16) atBot atBot := tendsto_id.atBot_div_const (by norm_num)
  have t1 : Tendsto (fun l => |k * exp (l / 16) / 16|) atBot (𝓝 0) := by simpa using (((tendsto_exp_atBot.comp t0).const_mul k).div_const 16).abs
  have t2 : Tendsto (fun l => |k * (-(l / 16) * exp (l / 16))|) atBot (𝓝 0) := by
    simpa using (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_neg_atBot_atTop.comp t0)).const_mul k).abs
  filter_upwards [eventually_lam (t1.eventually_le_const e), eventually_lam (t2.eventually_le_const e)] with b l1 l2
  refine ⟨_, (k * exp (lam j b.x / 16) / 16) • .id ℝ ℝ, l2 j _ b.normal, by rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]; exact l1 j _ b.normal, fun y _ => ?_⟩
  simp [feat, bregmanDivergence, root]; ring

theorem root_le_gap (j) (x y : Point n) : ‖root j y - root j x‖ ^ 2 ≤ 1 * gap x y := by
  rw [one_mul, Real.norm_eq_abs, sq_abs]
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (bregmanDivergence_nonneg _ _ _)) (by positivity)).trans (atomGap_le j x y)

theorem jet_power (j : Probe n) (k : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ b in deep n R,
    Jet (fun y : {y // Normal R b.ρ y} => root j y.1 - root j b.x) (fun y => k * (root j y.1 ^ 32 - root j b.x ^ 32)) ε := by
  have sm : ContDiff ℝ 2 fun w : ℝ => k * w ^ 32 := by fun_prop
  have ev (i : ℕ) (l : i ≤ 2) : ∀ᶠ w in 𝓝 0, ‖iteratedFDeriv ℝ i (fun w : ℝ => k * w ^ 32) w‖ ≤ ε / 2 :=
    ((sm.continuous_iteratedFDeriv (m := i) (mod_cast l)).norm.tendsto 0).eventually_le_const (by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; simpa [show 32 - i ≠ 0 by omega])
  obtain ⟨r, r0, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((ev 0 (by simp)).and ((ev 1 (by simp)).and (ev 2 le_rfl)))
  filter_upwards [eventually_root r0] with b l
  have := jet_of_le (C := ε / 2) (convex_closedBall 0 r) (fun _ _ => sm.contDiffAt) (fun w m => by
    have := h m; rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero] at this)
    (mem_closedBall_zero_iff.2 (l j _ b.normal)) fun y : {y // Normal R b.ρ y} => mem_closedBall_zero_iff.2 (l j _ y.2)
  exact ((this.sub (.const _ (k * root j b.x ^ 32))).mono (by linarith [this.abs_le ⟨_, b.normal⟩])).congr fun _ => by ring

theorem Normal.power (h : Normal R ρ y) (j) : ‖y.2.2 ⬝ᵥ atomVec (probe n j)‖ ^ 2 = root j y ^ 32 := by
  rw [← alphaAt, ← exp_log (h.pos j), root, h.lam_eq, ← exp_nat_mul, ← exp_nat_mul]; push_cast; ring_nf

theorem slope_touched_herm : (LinearFunctionalsControlled (n := n) R fun x y => herm y.2.2 - herm x.2.2) ∧ IsTouchedByUnit (n := n) R fun _ x y => -‖herm y.2.2 - herm x.2.2‖ ^ 2 := by
  obtain ⟨E, hE⟩ := exists_herm n
  have eq (b : Scene n R) (y) (h : Normal R b.ρ y) : herm y.2.2 - herm b.x.2.2 = ∑ j, (root j y ^ 32 - root j b.x ^ 32) • E j := by
    simp only [hE, h.power, b.normal.power, sub_smul, Finset.sum_sub_distrib]
  let L (j : Probe n) : Feat n →ₗ[ℝ] ℝ := ⟨⟨fun z => (z.2.2 j).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have l1 (j : Probe n) (k) : Low R fun _ x y => k * (root j y ^ 32 - root j x ^ 32) := .of_jet (L j) 1 (root_le_gap j) fun ε e => jet_power j k e
  have l2 (j : Probe n) : Low R fun _ x y => -(root j y ^ 32 - root j x ^ 32) ^ 2 := .of_jet (L j) 1 (root_le_gap j) fun ε e => by
    filter_upwards [jet_power j 1 e, jet_power j (-1) (ε := 1 / 6) (by norm_num)] with b p q
    exact ((p.mul q).mono (by linarith)).congr fun _ => by ring
  refine ⟨fun ℓ => (IsTouchedByUnit.sum .univ fun j => (l1 j (ℓ (E j))).isTouchedByUnit_of_low).congr fun b y h => by simp [eq b y h, mul_comm], ?_⟩
  refine ((IsTouchedByUnit.sum .univ fun j => (l2 j).isTouchedByUnit_of_low).const_mul (k := ∑ j, ‖E j‖ ^ 2) (by positivity)).mono 0 (.of_forall fun b => ⟨by simp, fun y h => ?_⟩)
  rw [eq b y h, add_zero, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff, mul_comm]
  grw [norm_sum_le]; simp only [norm_smul]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by simp)

theorem herm_near {q : Vec n} (h : Upper q) : ‖herm q - herm (axis n)‖ ≤ 2 * ‖q - axis n‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    have : (herm q - herm (axis n)) i k = (q - axis n) i * star (q k) + axis n i * star ((q - axis n) k) := by simp [herm]; ring
    rw [this]; refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    grw [norm_le_pi_norm (q - axis n) i, norm_le_pi_norm (q - axis n) k, norm_le_pi_norm q, norm_le_pi_norm (axis n), norm_le_len q, norm_le_len (axis n)]
    rw [h.len_eq, len_axis]; linarith

theorem slope_touched_herm_sub_axis : LinearFunctionalsControlled R fun _ y => herm y.2.1 - herm (axis n) := fun ℓ => by
  let L : Vec n →ₗ[ℝ] Mat n := ⟨⟨fun v i k => v i * star (axis n k) + axis n i * star (v k), fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp; ring⟩
  refine (slope_touched_sub_axis (ℓ ∘ₗ L)).smooth default 0 (norm_nonneg ℓ.toContinuousLinearMap) fun b y _ => ?_
  rw [sub_zero, LinearMap.comp_apply, ← map_sub]
  refine ℓ.toContinuousLinearMap.le_opNorm_of_le (le_add_of_nonneg_of_le (sq_nonneg _)
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_))
  rw [show (herm y.2.1 - herm (axis n) - L (y.2.1 - axis n)) i k = (y.2.1 - axis n) i * star ((y.2.1 - axis n) k) by simp [herm, L]; ring, norm_mul, norm_star, sq]
  gcongr <;> exact norm_le_pi_norm _ _

theorem eventually_isTouchedByUnit_feat_add_gap (ℓ : Feat n →L[ℝ] ℝ) : ∀ᶠ A in atTop, IsTouchedByUnit R fun _ x y => ℓ (feat x y) + A * gap x y := by
  let m (j : Probe n) : ℝ × ℝ × Vec n →ₗ[ℝ] ℝ := ℓ.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _ ∘ₗ .single ℝ (fun _ => ℝ × ℝ × Vec n) j
  let d : Displacement₂ n →ₗ[ℝ] ℝ := ℓ.toLinearMap ∘ₗ .inl ℝ _ _
  have label : LinearFunctionalsControlled (n := n) R fun x y => y.1 - x.1 := fun ℓ => by
    let L (k : Fin n) : Vec n →ₗ[ℝ] Mat n := .pi fun i => LinearMap.single ℝ (fun _ => ℂ) k ∘ₗ ((2⁻¹ : ℝ) • .proj i)
    refine (IsTouchedByUnit.sum .univ fun k => slope_touched_off_probe (k, k, true) (ℓ ∘ₗ L k)).congr fun b y _ => ?_
    simp only [LinearMap.comp_apply, ← map_sum]; congr 1; ext i k
    have this (k : Fin n) : off (k, k, true) b.x y i = (y.1 - b.x.1) i ⬝ᵥ atomVec (probe n (k, k, true)) := by rw [off_eq]; rfl
    simp [L, this, dotProduct_atomVec_probe]; ring
  have each (j : Probe n) := (low_root (R := R) j (m j (1, 0))).isTouchedByUnit_of_low.add (isTouchedByUnit_lam_mul (ψ := fun e => (m j).toContinuousLinearMap (0, 1, e)) (by fun_prop) j)
  have all := ((((label (d ∘ₗ .inl ℝ _ _)).add (slope_touched_sub_axis (d ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _))).add (slope_touched_herm.1 (d ∘ₗ .inr ℝ _ _ ∘ₗ .inr ℝ _ _))).add
    (slope_touched_herm_sub_axis (ℓ.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ _ _))).add (IsTouchedByUnit.sum .univ each)
  replace all : IsTouchedByUnit R fun _ x y => ℓ (feat x y) - ∑ j, m j (1, 0) * bregmanDivergence j x y := all.congr fun b y _ => by
    have e1 (z : Feat n) : ℓ z = d (z.1.1, 0) + d (0, z.1.2.1, 0) + d (0, 0, z.1.2.2) + ℓ (0, z.2.1, 0) + ∑ j, m j (z.2.2 j) := by
      simp only [m, d, LinearMap.comp_apply, ← map_sum, ContinuousLinearMap.coe_coe, ← map_add]; simp [Finset.univ_sum_single]
    have e2 (j) (w l : ℝ) (e : Vec n) : m j (w, l, l • e) = w * m j (1, 0) + l * m j (0, 1, e) := by simp only [← smul_eq_mul, ← map_smul, ← map_add]; simp
    rw [e1 (feat _ _), add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
    simp only [feat, e2, LinearMap.coe_toContinuousLinearMap']; ring
  filter_upwards [eventually_ge_atTop (∑ j, |m j (1, 0)|)] with A l
  refine all.mono 0 (.of_forall fun b => ⟨by simp [b.gap_self, bregmanDivergence], fun y _ => ?_⟩)
  have := gap_nonneg b.x y
  grw [← l]
  rw [add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_mul]; gcongr with j
  rw [← neg_mul]
  exact mul_le_mul (neg_le_abs _) ((le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)).trans (atomGap_le j _ _)) (bregmanDivergence_nonneg _ _ _) (abs_nonneg _)

theorem isTouchedByUnit_gap : IsTouchedByUnit (n := n) R fun _ x y => 5 * ∑ j, (root j y - root j x - lam j y) - gap x y := by
  have sm : ContDiff ℝ ∞ fun e : Vec n => ∑ i, ‖e i‖ ^ 2 - 5 := (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℝ).sub contDiff_const
  refine (((isTouchedByUnit_label.add isTouchedByUnit_sine).add slope_touched_herm.2).add (IsTouchedByUnit.sum .univ fun j => (low_root j 5).isTouchedByUnit_of_low.add (isTouchedByUnit_lam_mul sm j))).mono 0 ?_
  filter_upwards [eventually_lam (eventually_le_atBot 0)] with b l
  refine ⟨by simp [b.gap_self, b.centred, bregmanDivergence, off, Finset.mul_sum, mul_comm], fun y h => ?_⟩
  have h1 : ‖displacement₃ (axis n) b.x y‖ ^ 2 ≤ ‖y.1 - b.x.1‖ ^ 2 + (‖y.2.1 - axis n‖ ^ 2 + ‖herm y.2.2 - herm b.x.2.2‖ ^ 2) := by
    have m (a b : ℝ) : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by obtain e | e := max_choice a b <;> simp [e, sq_nonneg]
    exact (m _ _).trans (add_le_add le_rfl (m _ _))
  have h2 : ∑ j, (5 * (root j y - root j b.x - bregmanDivergence j b.x y) + lam j y * (∑ i, ‖off j b.x y i‖ ^ 2 - 5)) ≤ ∑ j, (5 * (root j y - root j b.x - lam j y) - atomGap j b.x y) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨le, e⟩ := le_bregmanDivergence j b.x y
    have a1 : exp (lam j y / 32) + exp (lam j b.x / 32) ≤ 1 + 1 := add_le_add (exp_le_one_iff.2 (by linarith [l j y h])) (exp_le_one_iff.2 (by linarith [l j _ b.normal]))
    have a2 : (root j y - root j b.x) ^ 2 ≤ (1 + 1) ^ 2 * bregmanDivergence j b.x y := by rw [e, e, sq_sub_sq, mul_pow]; gcongr
    have a3 : ‖off j b.x y‖ ^ 2 ≤ len (off j b.x y) ^ 2 := by gcongr; exact norm_le_len _
    rw [atomGap, ← len_sq, abs_of_nonpos (l j y h)]; nlinarith [l j y h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  rw [gap]; linarith [h.upper.le_sine]

theorem exists_absorb (n : ℕ) [NeZero n] (R D : ℝ) : ∃ A ≥ 1, ∀ᶠ K in atTop, ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℕ → Point n → Point n → ℝ) (C : ι → ℝ), (∀ i, Combo (u i) K) ∧
    ∀ᶠ b in deep n R, ∀ ℓ : Feat n →L[ℝ] ℝ, ‖ℓ‖ ≤ D → ∃ a ∈ stdSimplex ℝ ι, ∃ c : ι → ℝ, (∀ i, |c i| ≤ C i) ∧ ∀ y, Normal R b.ρ y →
      let F := A * ∑ j, (root j y - root j b.x - lam j y) + ℓ (feat b.x y) + ∑ i, a i * (u i b.M b.x y - c i)
      D * gap b.x y ≤ F ∧ (y = b.x → F = 0) := by
  obtain ⟨s, net⟩ := exists_net (Feat n →L[ℝ] ℝ) D
  obtain ⟨A, pay, big⟩ := ((eventually_all.2 fun i : s => eventually_isTouchedByUnit_feat_add_gap (R := R) i.1).and (eventually_ge_atTop (-D))).exists
  choose u κ combo low using fun i => (pay i).add (isTouchedByUnit_gap.const_mul (k := A + D + 1) (by linarith))
  obtain ⟨v, cv, lv⟩ := exists_sigma (n := n) R
  replace lv : Low R v := lv.mono (.of_forall fun b => ⟨by simp [b.centred], fun y _ => by linarith [sine_nonneg y.2.1]⟩)
  refine ⟨5 * (A + D + 1), by linarith, (eventually_all.2 fun i => eventually_ge_atTop (κ i)).mono fun K hK => ?_⟩
  choose C ev using fun i => (low i).add (lv.const_mul (sub_nonneg.2 (hK i)))
  refine ⟨s, inferInstance, fun i M x y => u i M x y + (K - κ i) * v M x y, C, fun i => by simpa using (combo i).add (K - κ i) cv, ?_⟩
  filter_upwards [eventually_all.2 fun i => ev i 1 one_pos] with b h ℓ hℓ
  choose c e h1 h2 h3 h4 using h
  obtain ⟨a, ha, rfl⟩ := net e h2 ℓ hℓ
  refine ⟨a, ha, c, h1, fun y hy => ?_⟩
  have mean (r : ℝ) : r = ∑ i, a i * r := by rw [← Finset.sum_mul, ha.2, one_mul]
  dsimp only
  rw [mean (5 * _ * _), mean (D * _)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← mul_add]
  refine ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [h4 i y hy]) (ha.1 i), ?_⟩
  rintro rfl
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (by have := h3 i; simp only [b.gap_self] at this; linarith)

end FormsAsCovers.Infinity.Unit
