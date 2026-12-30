import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SlopeRemoval
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.UnitaryFrames

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real

variable {n M : ℕ} {R ρ C D : ℝ} {x y : Point n} {S : Set (Point n)} {f g : Point n → Point n → ℝ}

abbrev Affine (n : ℕ) := Coords n × (Probe n → ℝ × Vec n)

def affine (x y : Point n) : Affine n := (coords y - coords x, fun j => (lam j y, lam j y • off j x y))

def slowLoss (j : Probe n) (x y : Point n) : ℝ := (√(-lam j y))⁻¹ - (√(-lam j x))⁻¹ - (2 * √(-lam j x) ^ 3)⁻¹ * (lam j y - lam j x)

def fullGap (x y : Point n) : ℝ := ‖coords y - coords x‖ ^ 2 + ∑ j, (|lam j y| * ‖off j x y‖ ^ 2 + slowLoss j x y)

def Touch (M : ℕ) (S : Set (Point n)) (f : Point n → Point n → ℝ) : Prop :=
  ∃ U : S → Point n → ℝ, LeafUnits M U ∧ ∀ x : S, U x x = f x x ∧ ∀ y ∈ S, U x y ≤ f x y

namespace Touch

theorem add : Touch M S f → Touch M S g → Touch M S fun x y => f x y + g x y
  | ⟨_, a, b⟩, ⟨_, c, d⟩ => ⟨_, a.add c, fun x => ⟨congrArg₂ _ (b x).1 (d x).1, fun y h => add_le_add ((b x).2 y h) ((d x).2 y h)⟩⟩

theorem const_mul (z : 0 ≤ C) : Touch M S f → Touch M S fun x y => C * f x y
  | ⟨_, a, b⟩ => ⟨_, a.mul (c := fun _ => C) _ fun _ => le_rfl, fun x => ⟨congrArg _ (b x).1, fun y h => mul_le_mul_of_nonneg_left ((b x).2 y h) z⟩⟩

theorem mono : Touch M S f → (∀ x ∈ S, f x x = g x x ∧ ∀ y ∈ S, f x y ≤ g x y) → Touch M S g
  | ⟨_, a, b⟩, e => ⟨_, a, fun x => ⟨(b x).1.trans (e x x.2).1, fun y h => ((b x).2 y h).trans ((e x x.2).2 y h)⟩⟩

theorem congr (h : Touch M S f) (e : ∀ x ∈ S, ∀ y ∈ S, f x y = g x y) : Touch M S g := h.mono fun x a => ⟨e x a x a, fun y b => (e x a y b).le⟩

end Touch

def Mild (S : Set (Point n)) (f : Point n → Point n → ℝ) (C : ℝ) : Prop := ∃ B, ∀ x ∈ S, ∃ (c : ℝ) (ℓ : Affine n →L[ℝ] ℝ), |c| ≤ B ∧ ‖ℓ‖ ≤ C ∧
  f x x = c + ℓ (affine x x) ∧ ∀ y ∈ S, c + ℓ (affine x y) ≤ f x y + C * fullGap x y

theorem Mild.const_mul (z : 0 ≤ D) : Mild S f C → Mild S (fun x y => D * f x y) (D * C)
  | ⟨B, h⟩ => ⟨D * B, fun x m => by
    obtain ⟨c, ℓ, a1, a2, a3, a4⟩ := h x m
    exact ⟨D * c, D • ℓ, by rw [abs_mul, abs_of_nonneg z]; gcongr, by rw [norm_smul, Real.norm_of_nonneg z]; gcongr, by simp [a3, mul_add],
      fun y h => by simp; linarith [mul_le_mul_of_nonneg_left (a4 y h) z]⟩⟩

theorem patch_mono {ρ'} (l : ρ ≤ ρ') : leafPatch n R ρ ⊆ leafPatch n R ρ' := fun _ h => ⟨h.1, h.2.1, h.2.2.trans l⟩

variable [NeZero n]

theorem eventually_scene {P : Scene n ((n + 1) * R) → Prop} (h : ∀ᶠ b in deep n _, P b) : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 0,
    ∀ x (m : x ∈ leafPatch n R z.2), P ⟨z.1, z.2, view x x, normal_view x m, view_self m.1.p_ne⟩ := (eventually_comap.1 h).mono fun _ h _ _ => h _ rfl

theorem eventually_patch {P : ℝ → Prop} (h : ∀ᶠ l in atBot, P l) : ∀ᶠ ρ in 𝓝 0, ∀ x ∈ leafPatch n R ρ, ∀ j, P (lam j x) :=
  (eventually_scene (eventually_lam (n := n) h)).curry.exists.choose_spec.mono fun _ h x m j => lam_view x m.1.p_ne j ▸ h x m j _ (normal_view x m)

theorem exists_viewInv (n : ℕ) [NeZero n] : ∃ C ≥ 0, ∀ x : Point n, x.2.1 ≠ 0 → ∃ L : Feat n →L[ℝ] Affine n, ‖L‖ ≤ C ∧ ∀ y, y.2.1 ≠ 0 →
    L (feat (view x x) (view x y)) = affine x y ∧ fullGap x y ≤ C ^ 2 * gap (view x x) (view x y) + ∑ j, slowLoss j x y := by
  obtain ⟨C, c, h⟩ := exists_undo n
  obtain ⟨D, d1, d2⟩ := exists_ge_ge (2 * C) (n + 1)
  have d0 : 1 ≤ D := by linarith
  refine ⟨D, by linarith, fun x hx => ?_⟩
  obtain ⟨L, l, e⟩ := h x
  let B : Feat n →ₗ[ℝ] Affine n := .prod (L.toLinearMap ∘ₗ ⟨⟨fun z => (z.1.1, z.2.1, z.1.2.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    ((LinearMap.prodMap .id ((frame x).symm.toLinearMap.restrictScalars ℝ) ∘ₗ .snd ℝ ℝ (ℝ × Vec n)).compLeft _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _)
  have hB (z) : B z = (L (z.1.1, z.2.1, z.1.2.2), fun j => ((z.2.2 j).2.1, (frame x).symm (z.2.2 j).2.2)) := rfl
  refine ⟨B.toContinuousLinearMap, ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => ?_, fun y hy => ?_⟩
  · have z0 := norm_nonneg z
    generalize hr : ‖z‖ = r at z0 ⊢
    have := hr.le
    simp only [norm_prod_le_iff] at this
    obtain ⟨⟨a1, -, a2⟩, a3, a4⟩ := this
    rw [LinearMap.coe_toContinuousLinearMap', hB]
    refine norm_prod_le_iff.2 ⟨L.le_of_opNorm_le_of_le (by linarith) (by simp only [norm_prod_le_iff]; exact ⟨a1, a3, a2⟩), (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
    have := (norm_le_pi_norm _ j).trans a4
    simp only [norm_prod_le_iff] at this ⊢
    exact ⟨this.2.1.trans (le_mul_of_one_le_left z0 d0), (frame_le x _).2.trans (by rw [LinearEquiv.apply_symm_apply]; gcongr; exact this.2.2)⟩
  have eq : coords y - coords x = L ((view x y).1 - (view x x).1, herm (view x y).2.1 - herm (axis n), herm (view x y).2.2 - herm (view x x).2.2) := by
    rw [e y hy, e x hx, view_self hx, ← map_sub]; rfl
  refine ⟨by simp [hB, feat, displacement₃, affine, eq, lam_view x hy, off_view, ← Complex.coe_smul], ?_⟩
  rw [fullGap, gap, Finset.sum_add_distrib, ← add_assoc, mul_add, Finset.mul_sum, ← mul_pow]; gcongr ?_ ^ 2 + ∑ j, ?_ + _ with j
  · rw [eq]; grw [← d1, mul_comm 2 C, mul_assoc]
    refine L.le_of_opNorm_le_of_le l ?_
    have z := norm_nonneg (displacement₃ (axis n) (view x x) (view x y))
    generalize hr : ‖displacement₃ (axis n) (view x x) (view x y)‖ = r at z
    have := hr.le
    simp only [displacement₃, norm_prod_le_iff] at this ⊢
    exact ⟨by linarith [this.1], by linarith [this.2.1, herm_near (upper_view x hy)], by linarith [this.2.2]⟩
  · grw [(frame_le x (off j x y)).2, d2]
    rw [mul_pow, mul_left_comm, atomGap, lam_view x hy, off_view]; gcongr
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (bregmanDivergence_nonneg _ _ _))

omit [NeZero n] in
theorem slowLoss_eq {j} (hx : lam j x < 0) (hy : lam j y < 0) :
    slowLoss j x y = (√(-lam j y) - √(-lam j x)) ^ 2 * (√(-lam j y) + 2 * √(-lam j x)) / (2 * √(-lam j x) ^ 3 * √(-lam j y)) := by
  have a := sqrt_pos.2 (neg_pos.2 hx); have b := sqrt_pos.2 (neg_pos.2 hy)
  rw [slowLoss, show lam j y - lam j x = √(-lam j x) ^ 2 - √(-lam j y) ^ 2 by rw [sq_sqrt, sq_sqrt] <;> linarith]; field_simp; ring

omit [NeZero n] in
theorem slowLoss_nonneg {j} (hx : lam j x ≤ -1) (hy : lam j y ≤ -1) : 0 ≤ slowLoss j x y := by rw [slowLoss_eq (by linarith) (by linarith)]; positivity

theorem exists_touch (n : ℕ) [NeZero n] (R : ℝ) : ∃ A > 0, ∀ᶠ K in atTop, ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 0, ∀ S ⊆ leafPatch n R z.2, ∀ f, Mild S f 1 →
    Touch z.1 S fun x y => A * polar K y + f x y := by
  obtain ⟨C, c0, undo⟩ := exists_viewInv n
  obtain ⟨A, a1, ev⟩ := exists_absorb n ((n + 1) * R) (C ^ 2 + 2 * C)
  have a0 : 0 < A := by linarith
  refine ⟨A, a0, ((tendsto_id.const_mul_atTop a0).eventually ev).mono fun K ⟨ι, _, u, B, combo, ev⟩ => ?_⟩
  have lim : Tendsto (fun l : ℝ => A * (2 * √(-l) ^ 3)⁻¹) atBot (𝓝 0) :=
    (((tendsto_pow_atTop three_ne_zero).comp (tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop)).const_mul_atTop two_pos).const_div_atTop A
  filter_upwards [eventually_scene ev, tendsto_fst.eventually (eventually_all.2 fun i => (combo i).leafUnits R),
    tendsto_snd.eventually (eventually_patch (n := n) (R := R) ((eventually_le_atBot (-1)).and (lim.eventually_le_const (u := (Fintype.card (Probe n) : ℝ)⁻¹) (by positivity))))]
    with ⟨M, ρ⟩ ev units small S sub f ⟨B', mild⟩
  dsimp only [id] at ev units small sub ⊢
  choose U hU eU using fun i => units i (X := S) (·.1) fun x => (sub x.2).2.1
  suffices ∀ x : S, ∃ a ∈ stdSimplex ℝ ι, ∃ c, |c| ≤ ∑ i, B i + B' + A * ∑ _j : Probe n, 3 ∧ ∀ y ∈ S,
      c + ∑ i, -a i * U i x y ≤ A * polar K y + f x y ∧ (y = x → c + ∑ i, -a i * U i x y = A * polar K y + f x y) by
    choose a ha c hc h using this
    refine ⟨_, (LeafUnits.const ⟨_, hc⟩).add (.sum .univ fun i => (hU i).mul (c := fun x => -a x i) 1 fun x => ?_), fun x => ⟨(h x x x.2).2 rfl, fun y m => (h x y m).1⟩⟩
    rw [abs_neg, abs_of_nonneg ((ha x).1 i)]; exact (mem_Icc_of_mem_stdSimplex (ha x) i).2
  intro ⟨x, mx⟩
  obtain ⟨c, ℓ, h1, h2, h3, h4⟩ := mild x mx
  obtain ⟨L, l1, l2⟩ := undo x (sub mx).1.p_ne
  obtain ⟨m, m1, m2⟩ : ∃ m : Affine n →L[ℝ] ℝ, ‖m‖ ≤ 1 ∧ ∀ y, m (affine x y) = A * ∑ j, (2 * √(-lam j x) ^ 3)⁻¹ * lam j y := by
    refine ⟨∑ j, (A * (2 * √(-lam j x) ^ 3)⁻¹) • .fst ℝ ℝ (Vec n) ∘L .proj (φ := fun _ : Probe n => ℝ × Vec n) j ∘L .snd ℝ _ _, ?_, fun y => by simp [affine, Finset.mul_sum, mul_assoc]⟩
    refine (norm_sum_le_of_le _ (n := fun _ => (Fintype.card (Probe n) : ℝ)⁻¹) fun j _ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_le_one)
    exact norm_mul_le_of_le ((Real.norm_of_nonneg (by positivity)).trans_le (small x (sub mx) j).2) ((norm_fst_le (z.2 j)).trans ((norm_le_pi_norm z.2 j).trans (norm_snd_le z)))
  obtain ⟨a, ha, d, hd, key⟩ := ev x (sub mx) ((ℓ + m).comp L) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by grw [norm_add_le, h2, m1, l1]; nlinarith))
  refine ⟨a, ha, ∑ i, a i * d i + c + A * ∑ j, (root j x + (√(-lam j x))⁻¹ - (2 * √(-lam j x) ^ 3)⁻¹ * lam j x), ?_, fun y my => ?_⟩
  · grw [abs_add_three, abs_mul, abs_of_pos a0, Finset.abs_sum_le_sum_abs, Finset.abs_sum_le_sum_abs]; gcongr with i _ j
    · rw [abs_mul, abs_of_nonneg (ha.1 i)]; exact (mul_le_of_le_one_left (abs_nonneg _) (mem_Icc_of_mem_stdSimplex ha i).2).trans (hd i)
    have l := (small x (sub mx) j).1
    have s : 1 ≤ √(-lam j x) := one_le_sqrt.2 (by linarith)
    have : (2 * √(-lam j x) ^ 3)⁻¹ * lam j x = -((√(-lam j x))⁻¹ / 2) := by field_simp; rw [sq_sqrt] <;> linarith
    rw [this, sub_neg_eq_add, root, abs_of_nonneg (by positivity)]; linarith [inv_le_one_of_one_le₀ s, exp_le_one_iff.2 (by linarith : lam j x / 16 ≤ 0)]
  obtain ⟨e, le⟩ := l2 y (sub my).1.p_ne
  obtain ⟨k1, k2⟩ := key _ (normal_view x (sub my))
  have e1 : ∑ i, a i * (u i M (view x x) (view x y) - d i) = A * K * log (len y.2.1) - ∑ i, -a i * U i ⟨x, mx⟩ y - ∑ i, a i * d i := by
    simp [eU _ ⟨x, mx⟩ y (sub my).1, mul_sub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha.2]; ring
  have e2 : polar K y = K * log (len y.2.1) + (∑ j, (root j y - root j x - lam j y) + ∑ j, (2 * √(-lam j x) ^ 3)⁻¹ * lam j y + ∑ j, slowLoss j x y +
      ∑ j, (root j x + (√(-lam j x))⁻¹ - (2 * √(-lam j x) ^ 3)⁻¹ * lam j x)) := by
    simp only [polar, ← Finset.sum_add_distrib, slowLoss, root, lam]; congr 2; ext; ring
  simp only [lam_view x (sub my).1.p_ne, lam_view x (sub mx).1.p_ne, root, e1, ContinuousLinearMap.comp_apply, e, ContinuousLinearMap.add_apply, m2] at k1 k2
  rw [e2]; simp only [root]
  constructor
  · have s := mul_le_mul_of_nonneg_right a1 (Finset.sum_nonneg (s := .univ) fun j _ => slowLoss_nonneg (small x (sub mx) j).1 (small y (sub my) j).1)
    linarith [h4 y my, mul_nonneg c0 (gap_nonneg (view x x) (view x y))]
  · rintro rfl
    rw [show ∑ j, slowLoss j y y = 0 by simp [slowLoss]]; linarith [k2 rfl]

variable (n) in
structure Master (R ρ K c : ℝ) (M₀ : ℕ) : Prop where
  pos : 0 < ρ
  gap_pos : 0 < c
  lam_le : ∀ x ∈ leafPatch n R ρ, ∀ j, lam j x ≤ -1
  touch : ∀ M ≥ M₀, ∀ {S}, S ⊆ leafPatch n R ρ → ∀ {A k f}, 0 < A → |k| ≤ A → Mild S f (A * c) → Touch M S fun x y => A * polar K y + k * log (len y.2.1) + f x y

theorem exists_master (n : ℕ) [NeZero n] (R : ℝ) : ∃ ρ K c M₀, Master n R ρ K c M₀ := by
  obtain ⟨B, b, ev⟩ := exists_touch n R
  obtain ⟨K, ev⟩ := eventually_atTop.1 ev
  obtain ⟨⟨M₀, ρ⟩, ⟨-, r⟩, h⟩ := (atTop_basis.prod Metric.nhds_basis_closedBall).eventually_iff.1
    (((ev K le_rfl).and (ev (K + 2) (by simp))).and (tendsto_snd.eventually (eventually_patch (n := n) (R := R) (eventually_le_atBot (-1)))))
  replace h (M) (l : M₀ ≤ M) := h (x := (M, ρ)) ⟨l, mem_closedBall_zero_iff.2 (abs_of_pos r).le⟩
  refine ⟨ρ, K + 1, B⁻¹, M₀, r, inv_pos.2 b, (h _ le_rfl).2, fun M l S sub A k f a hk m => ?_⟩
  have m := m.const_mul (D := B / A) (by positivity)
  rw [show B / A * (A * B⁻¹) = 1 by field_simp] at m
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  exact ((((h M l).1.1 S sub _ m).const_mul (C := (A - k) / (2 * B)) (div_nonneg (by linarith) (by positivity))).add
    (((h M l).1.2 S sub _ m).const_mul (C := (A + k) / (2 * B)) (div_nonneg (by linarith) (by positivity)))).congr fun _ _ _ _ => by
      simp only [polar]; generalize (Finset.univ : Finset (Probe n)).sum (M := ℝ) _ = s; field_simp; ring

end FormsAsCovers.Infinity.Unit
