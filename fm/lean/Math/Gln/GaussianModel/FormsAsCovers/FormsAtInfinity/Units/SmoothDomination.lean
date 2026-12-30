import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.StrictConvexity

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real

variable {n M M₀ : ℕ} {R ρ K c C D : ℝ} {x y : Point n} {S : Set (Point n)} {f : Point n → Point n → ℝ}

theorem Jet.self {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {δ : Y → W} {f : Y → ℝ} (h : Jet δ f C) {x} (z : δ x = 0) :
    ∃ ℓ : W →L[ℝ] ℝ, ‖ℓ‖ ≤ C ∧ ∀ y, |f y - f x - ℓ (δ y)| ≤ C * ‖δ y‖ ^ 2 := by
  obtain ⟨c, ℓ, -, a, b⟩ := h
  obtain rfl : f x = c := by simpa [z, sub_eq_zero] using (b x).2
  exact ⟨ℓ, a, fun y => (b y).2⟩

theorem dominates_of_touch {H h : Point n → ℝ} (t : ∀ k : ℝ, |k| = 1 → Touch M S fun _ y => H y + k * h y) : LeafDominates M S H h :=
  ⟨(t 1 abs_one).congr (g := fun _ y => H y + h y) (by simp), (t (-1) (by simp)).congr (g := fun _ y => H y - h y) (by simp [sub_eq_add_neg])⟩

theorem coords_le (h : x ∈ leafPatch n R ρ) : ‖coords x‖ ≤ max R (max 1 (ρ ^ 2)) := by
  have z := len_pos h.1.p_ne
  refine max_le_max h.2.1.1 (max_le_max ?_ ?_) <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_ <;>
    simp only [coords, norm_div, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg z.le]
  · refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [sq]; gcongr <;> exact (norm_le_pi_norm _ _).trans (norm_le_len _)
  · grw [norm_le_pi_norm x.2.2 i, norm_le_pi_norm x.2.2 k, ← h.2.2]; linarith

namespace Master

variable (m : Master n R ρ K c M₀)
include m

theorem loss_nonneg (hx : x ∈ leafPatch n R ρ) (hy : y ∈ leafPatch n R ρ) (j) : 0 ≤ |lam j y| * ‖off j x y‖ ^ 2 + slowLoss j x y :=
  add_nonneg (by positivity) (slowLoss_nonneg (m.lam_le x hx j) (m.lam_le y hy j))

theorem mild_of_le (sub : S ⊆ leafPatch n R ρ) (B : ℝ) (h : ∀ x ∈ S, |f x x| ≤ B ∧ ∃ ℓ : Coords n →L[ℝ] ℝ, ‖ℓ‖ ≤ C ∧
    ∀ y ∈ S, f x x + ℓ (coords y - coords x) ≤ f x y + C * ‖coords y - coords x‖ ^ 2) : Mild S f C := ⟨B, fun x hx => by
  obtain ⟨a, ℓ, b, e⟩ := h x hx
  have z := (norm_nonneg _).trans b
  refine ⟨_, ℓ.comp (.fst ℝ _ _), a, (ℓ.opNorm_comp_le _).trans (by grw [b, ContinuousLinearMap.norm_fst_le, mul_one]), by simp [affine], fun y hy => (e y hy).trans ?_⟩
  gcongr; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => m.loss_nonneg (sub hx) (sub hy) j)⟩

theorem mild_of_jet (sub : S ⊆ leafPatch n R ρ) (h : ∀ x ∈ S, Jet (fun y : S => coords y.1 - coords x) (fun y => f x y.1) C) : Mild S f C :=
  m.mild_of_le sub C fun x hx => ⟨(h x hx).abs_le ⟨x, hx⟩, ((h x hx).self (x := ⟨x, hx⟩) (sub_self _)).imp fun _ e => ⟨e.1, fun y hy => by linarith [(abs_le.1 (e.2 ⟨y, hy⟩)).1]⟩⟩

theorem dominates (sub : S ⊆ leafPatch n R ρ) {h : Point n → ℝ} (z : 0 < C) (e : ∀ k : ℝ, |k| = 1 → Mild S (fun _ y => k * h y) C) (l : M₀ ≤ M) :
    LeafDominates M S (fun x => C / c * polar K x) h := dominates_of_touch fun k hk => by
  have a := div_pos z m.gap_pos
  simpa using m.touch M l sub (k := 0) (f := fun _ y => k * h y) a (by simpa using a.le) (by rw [div_mul_cancel₀ _ m.gap_pos.ne']; exact e k hk)

theorem smooth (h) (s : ContDiff ℝ 2 h) : ∃ C > 0, ∀ M ≥ M₀, LeafDominates M (leafPatch n R ρ) (fun x => C * polar K x) fun x => h (coords x) := by
  obtain ⟨C, z, j⟩ := exists_jet (convex_closedBall (0 : Coords n) (max R (max 1 (ρ ^ 2)))) (isCompact_closedBall _ _) fun _ _ => s.contDiffAt
  exact ⟨_, div_pos z m.gap_pos, fun M => m.dominates le_rfl z fun k hk => m.mild_of_jet le_rfl fun x hx =>
    ((j _ (mem_closedBall_zero_iff.2 (coords_le hx)) fun y : leafPatch n R ρ => mem_closedBall_zero_iff.2 (coords_le y.2)).const_mul k).mono (by rw [hk, one_mul])⟩

theorem atom (j) (ψ : Vec n → ℝ) (s : ContDiff ℝ 2 ψ) : ∃ C > 0, ∀ M ≥ M₀,
    LeafDominates M (leafPatch n R ρ) (fun x => C * polar K x) fun x => logAtom (probe n j) x * ψ (address x (probe n j)) := by
  obtain ⟨C, z, jet⟩ := exists_jet (convex_closedBall (0 : Vec n) (n * ‖atomVec (probe n j)‖ * R)) (isCompact_closedBall _ _) fun _ _ => s.contDiffAt
  have z2 : 0 < 2 * C := by positivity
  refine ⟨_, div_pos z2 m.gap_pos, fun M => m.dominates le_rfl z2 fun k hk => ⟨0, fun x hx => ?_⟩⟩
  replace jet := (jet _ (mem_closedBall_zero_iff.2 (hx.2.1.address_le _)) fun y : leafPatch n R ρ => mem_closedBall_zero_iff.2 (y.2.2.1.address_le _)).const_mul k
  rw [hk, one_mul] at jet
  obtain ⟨ℓ, a, b⟩ := jet.self (x := ⟨x, hx⟩) (sub_self _)
  let L : Affine n →L[ℝ] ℝ := (ContinuousLinearMap.coprod ((k * ψ (address x (probe n j))) • .id ℝ ℝ) ℓ) ∘L .proj (φ := fun _ : Probe n => ℝ × Vec n) j ∘L .snd ℝ _ _
  have hL (z) : L z = k * ψ (address x (probe n j)) * (z.2 j).1 + ℓ (z.2 j).2 := rfl
  refine ⟨0, L, by simp, L.opNorm_le_bound z2.le fun w => ?_, by simp [hL, affine, off, lam]; ring, fun y hy => ?_⟩
  · obtain ⟨w1, w2⟩ := norm_prod_le_iff.1 ((norm_le_pi_norm w.2 j).trans (norm_snd_le w))
    exact (norm_add_le_of_le (norm_mul_le_of_le (jet.abs_le ⟨x, hx⟩) w1) (ℓ.le_of_opNorm_le_of_le a w2)).trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left (b ⟨y, hy⟩) (abs_nonneg (lam j y))
  rw [← abs_mul, ← off, mul_left_comm] at h1
  have h2 : |lam j y| * ‖off j x y‖ ^ 2 ≤ fullGap x y := le_add_of_nonneg_of_le (sq_nonneg _)
    ((le_add_of_nonneg_right (slowLoss_nonneg (m.lam_le x hx j) (m.lam_le y hy j))).trans (Finset.single_le_sum (fun j _ => m.loss_nonneg hx hy j) (Finset.mem_univ j)))
  have h3 : 0 ≤ C * fullGap x y := mul_nonneg z.le (le_trans (by positivity) h2)
  grw [h2] at h1
  rw [hL]; simp only [affine, map_smul, smul_eq_mul]; rw [← lam]; linarith [(abs_le.1 h1).1]

omit m in
theorem exists_columns (n : ℕ) : ∃ E : Probe n → Vec n →L[ℝ] Mat n, (∀ j v, ‖E j v‖ ≤ ‖v‖) ∧ ∀ x y : Point n, y.1 - x.1 = ∑ j, E j (off j x y) := by
  refine ⟨fun j => .pi fun i => .pi fun k => (if j = (k, k, true) then 2⁻¹ else 0 : ℝ) • .proj i, fun j v => ?_, fun x y => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    exact (norm_smul_le (if j = (k, k, true) then 2⁻¹ else 0 : ℝ) (v i)).trans ((mul_le_of_le_one_left (norm_nonneg _) (by split_ifs <;> norm_num)).trans (norm_le_pi_norm v i))
  · ext i k
    have : off (k, k, true) x y i = (y.1 - x.1) i ⬝ᵥ atomVec (probe n (k, k, true)) := by rw [off_eq]; rfl
    simp only [Finset.sum_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply]
    simp [this, dotProduct_atomVec_probe]; ring

theorem label [NeZero n] (h : Mat n → ℝ) (s : ContDiff ℝ 2 h) (ε) (z : 0 < ε) : ∃ ρ' > 0, ∀ M ≥ M₀, LeafDominates M (leafPatch n R ρ') (fun x => ε * polar K x) fun x => h x.1 := by
  obtain ⟨C, c0, jet⟩ := exists_jet (convex_closedBall (0 : Mat n) R) (isCompact_closedBall _ _) fun _ _ => s.contDiffAt
  obtain ⟨E, hE, eE⟩ := exists_columns n
  have := m.gap_pos
  obtain ⟨η, e, rfl⟩ : ∃ η > 0, 2 * η / c = ε := ⟨ε * c / 2, by positivity, by field_simp⟩
  let N : ℝ := Fintype.card (Probe n)
  have n0 : 0 < N := by positivity
  obtain ⟨r, ⟨l, big⟩, r0⟩ := ((((eventually_le_nhds m.pos).and (eventually_patch (n := n) (R := R) (((tendsto_abs_atBot_atTop.const_mul_atTop e).eventually_ge_atTop (C * N)).and
    (((tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop (pow_pos e 2)).eventually_ge_atTop (C ^ 2))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have neg {x} (hx : x ∈ leafPatch n R r) (j) : lam j x < 0 := by linarith [m.lam_le x (patch_mono l hx) j]
  refine ⟨r, r0, fun M => m.dominates (patch_mono l) (by positivity) fun k hk => ⟨C, fun x hx => ?_⟩⟩
  replace jet := (jet _ (mem_closedBall_zero_iff.2 hx.2.1.1) fun y : leafPatch n R r => mem_closedBall_zero_iff.2 y.2.2.1.1).const_mul k
  rw [hk, one_mul] at jet
  obtain ⟨ℓ, a, b⟩ := jet.self (x := ⟨x, hx⟩) (sub_self _)
  have le (j v) : |ℓ (E j v)| ≤ C * ‖v‖ := ℓ.le_of_opNorm_le_of_le a (hE j v)
  let L : Affine n →L[ℝ] ℝ := ∑ j, (lam j x)⁻¹ • ℓ ∘L E j ∘L .snd ℝ ℝ _ ∘L .proj (φ := fun _ : Probe n => ℝ × Vec n) j ∘L .snd ℝ _ _
  have hL (z) : L z = ∑ j, (lam j x)⁻¹ * ℓ (E j (z.2 j).2) := by simp [L]
  refine ⟨_, L, jet.abs_le ⟨x, hx⟩, (L.opNorm_le_bound e.le fun w => ?_).trans (by linarith), by simp [hL, affine, off], fun y hy => ?_⟩
  · rw [hL]; refine (norm_sum_le_of_le _ (n := fun _ => η * ‖w‖ / N) fun j _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact (mul_div_cancel₀ _ n0.ne').le)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_eq_div, div_le_div_iff₀ (abs_pos.2 (neg hx j).ne) n0]
    grw [le, norm_snd_le (w.2 j), norm_le_pi_norm w.2 j, norm_snd_le w]; nlinarith [(big x hx j).1, norm_nonneg w]
  have h1 := (abs_le.1 (b ⟨y, hy⟩)).1
  have h2 : ‖y.1 - x.1‖ ^ 2 ≤ N * ∑ j, ‖off j x y‖ ^ 2 := by rw [eE]; grw [norm_sum_le, hE]; exact sq_sum_le_card_mul_sum_sq
  suffices L (affine x y) + C * (N * ∑ j, ‖off j x y‖ ^ 2) ≤ ℓ (y.1 - x.1) + η * (2 * ∑ j, (|lam j y| * ‖off j x y‖ ^ 2 + slowLoss j x y)) by
    dsimp only at h1 ⊢; rw [fullGap]; nlinarith [mul_nonneg e.le (sq_nonneg ‖coords y - coords x‖)]
  simp only [hL, eE x y, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, affine, map_smul, smul_eq_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  suffices |((lam j x)⁻¹ * lam j y - 1) * ℓ (E j (off j x y))| ≤ η * (|lam j y| * ‖off j x y‖ ^ 2 + slowLoss j x y) by
    nlinarith [(abs_le.1 this).2, mul_le_mul_of_nonneg_right (big y hy j).1 (sq_nonneg ‖off j x y‖), mul_nonneg e.le (slowLoss_nonneg (m.lam_le x (patch_mono l hx) j) (m.lam_le y (patch_mono l hy) j))]
  rw [slowLoss_eq (neg hx j) (neg hy j), abs_mul, abs_of_neg (neg hy j)]; grw [le]
  have s1 := sqrt_pos.2 (neg_pos.2 (neg hx j)); have t1 := sqrt_pos.2 (neg_pos.2 (neg hy j))
  have s2 := neg_eq_iff_eq_neg.1 (sq_sqrt (neg_pos.2 (neg hx j)).le).symm; have t2 := neg_eq_iff_eq_neg.1 (sq_sqrt (neg_pos.2 (neg hy j)).le).symm
  have s3 := (big x hx j).2; have t3 := (big y hy j).2; have v0 := norm_nonneg (off j x y)
  simp only [Function.comp] at s3 t3
  generalize √(-lam j x) = s at s1 s2 s3 ⊢; generalize √(-lam j y) = t at t1 t2 t3 ⊢; generalize ‖off j x y‖ = v at v0 ⊢
  rw [s2, t2, neg_neg]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, mul_pow η]; grw [← four_mul_le_sq_add]
  calc _ = (t - s) ^ 2 * v ^ 2 / s ^ 4 * (C ^ 2 * (s + t) ^ 2) := by field_simp; ring
    _ ≤ (t - s) ^ 2 * v ^ 2 / s ^ 4 * (2 * (η ^ 2 * s) * t ^ 2 + 4 * (η ^ 2 * t) * s ^ 2) := by
        gcongr _ * ?_; grw [← s3, ← t3]; nlinarith [sq_nonneg (C * (s - t)), sq_nonneg (C * s)]
    _ = _ := by field_simp; ring

end Master

end FormsAsCovers.Infinity.Unit
