import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight
import Gln.GaussianModel.AllRanks.CuspForms.InvariantMeasure
import Gln.GaussianModel.AllRanks.ThetaLift.Poisson
import Gln.GaussianModel.AllRanks.Zeta.LaplaceTransform

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Module (finrank)

variable {n a b N M k l : ℕ} {E : Type} [Field E] [NumberField E] {X Y : Mat a b E} {σ : ℝ}

def length (X : Mat a b E) : ℝ := ∏ p : Fin a × Fin b, (1 + ‖arch (X p.1 p.2)‖)

def major (N k : ℕ) (X : Mat a b E) : ℝ := ∏ p : Fin a × Fin b, envelope N k (X p.1 p.2)

def Fits (N : ℕ) (X : Mat a b E) : Prop := ∀ i j, N * X i j ∈ integral E

theorem one_le_length (X : Mat a b E) : 1 ≤ length X := Finset.one_le_prod₀ fun _ _ => by simp
theorem length_pos (X : Mat a b E) : 0 < length X := one_pos.trans_le (one_le_length X)

theorem le_length (X : Mat a b E) (i j) : ‖arch (X i j)‖ ≤ length X := by
  rw [length, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j))]
  exact le_trans (by simp) (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun _ _ => by simp))

theorem major_nonneg (N k) (X : Mat a b E) : 0 ≤ major N k X := Finset.prod_nonneg fun _ _ => envelope_nonneg
theorem Fits.major (h : Fits N X) : major N k X = (length X ^ k)⁻¹ := by simp [Jacquet.major, envelope, h _ _, length, Finset.prod_pow]

theorem major_eq_zero (h : ¬Fits N X) : major N k X = 0 := by
  obtain ⟨i, j, h⟩ : ∃ i j, _ := by simpa only [Fits, not_forall] using h
  exact Finset.prod_eq_zero (Finset.mem_univ (i, j)) (ite_eq_right h)

theorem major_add (N k l) (X : Mat a b E) : major N (k + l) X = (length X ^ l)⁻¹ * major N k X := by
  by_cases h : Fits N X
  · simp [h.major, pow_add]
  · simp [major_eq_zero h]

theorem major_mono (h : k ≤ l) : major N l X ≤ major N k X := by
  obtain ⟨l, rfl⟩ := exists_add_of_le h
  rw [major_add]; exact mul_le_of_le_one_left (major_nonneg ..) (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_length X)))

theorem major_le {R : ℝ} (p : 0 ≤ R) (f : Fits N X → Fits M Y) (h : ∀ i j, 1 + ‖arch (Y i j)‖ ≤ R * (1 + ‖arch (X i j)‖)) :
    major N k X ≤ R ^ (a * b * k) * major M k Y := by
  by_cases e : Fits N X
  swap; · rw [major_eq_zero e]; exact mul_nonneg (by positivity) (major_nonneg ..)
  have : length Y ≤ R ^ (a * b) * length X := (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => h p.1 p.2).trans (by simp [Finset.prod_mul_distrib, length])
  have := length_pos X; have := length_pos Y
  rw [e.major, (f e).major, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀' (by positivity), pow_mul, ← mul_pow]; gcongr

theorem measurable_major {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {u : Z → Mat a b E} (c : Continuous u) :
    Measurable fun z => major N k (u z) := Finset.measurable_prod _ fun p _ =>
  .ite ((isOpen_nat_mul (N := N)).preimage (c.matrix_elem p.1 p.2)).measurableSet
    (((continuous_arch.comp (c.matrix_elem p.1 p.2)).norm.const_add 1).pow k).measurable.inv measurable_const

theorem exists_major {F : Mat a b E → ℂ} (r : IsRapid F) : ∃ N ≠ 0, ∀ k, ∃ C ≥ 0, ∀ X, ‖F X‖ ≤ C * major N k X :=
  have ⟨N, ne, h⟩ := Rapid.majorant r; ⟨N, ne, fun k => have ⟨C, p, h⟩ := h k; ⟨C, p, fun X => h fun p => X p.1 p.2⟩⟩

theorem integrable_major_add (ne : N ≠ 0) (l : finrank ℚ E < k) : Integrable fun y : Fin a × Fin b → Adele E => major N k (of y.curry) :=
  Integrable.fintype_prod (f := fun _ => envelope N k) fun _ => integrable_envelope (F := E) ne l

variable (n E) in
theorem exists_times (ne : N ≠ 0) : ∃ δ : GL (Fin n) E, ∀ (x : GA n E) i j, (global δ * x).1 i j = N * x.1 i j :=
  ⟨GeneralLinearGroup.scalar _ (.mk0 N (mod_cast ne)), fun x i j => by simp [← Edge.rationalMatrix_val, rationalMatrix, -map_natCast, map_natCast (algebraMap E (Adele E))]⟩

theorem Fits.mem (h : Fits N X) (i j) : N * X i j ∈ cube E (N * length X) := ⟨by rw [norm_arch_nat_mul]; grw [le_length], h i j⟩

theorem detNorm_scale_pow (t : ℝ) : detNorm (scale t : GA n E) = exp t ^ (finrank ℚ E * n) := by rw [detNorm_scale, ← Real.exp_nat_mul]; push_cast; ring_nf

variable (n E) in
theorem exists_detNorm_le (ne : N ≠ 0) : ∃ B ≥ 1, ∀ x : GA n E, Fits N x.1 → detNorm x ≤ B * length x.1 ^ (finrank ℚ E * n) := by
  obtain ⟨B, b⟩ := Constant.exists_inorm_le ((isCompact_cube (K := E) (r := 1)).matrix.image (continuous_id.matrix_det (n := Fin n)))
  obtain ⟨δ, e⟩ := exists_times n E ne
  refine ⟨max 1 (B * N ^ (finrank ℚ E * n)), le_max_left .., fun x h => ?_⟩
  have := length_pos x.1
  have p : 0 < N * length x.1 := by positivity
  have : detNorm (scale (-Real.log (N * length x.1)) * (global δ * x)) ≤ B := b _ ⟨_, fun i j => by
    have := Bounded.dilate_mul_mem (N := 1) ((small_one (K := E)).ge (h.mem i j)) (-Real.log (N * length x.1))
    rw [Real.exp_neg, Real.exp_log p, mul_inv_cancel₀ p.ne', small_one] at this
    rwa [Units.val_mul, scale_eq_torus, coe_torus, diagonal_mul, e], rfl⟩
  rw [map_mul, map_mul, detNorm_global, one_mul, detNorm_scale_pow, Real.exp_neg, Real.exp_log p, inv_pow, inv_mul_le_iff₀' (by positivity)] at this
  grw [this, ← le_max_right, mul_pow, mul_assoc]

variable (n E) in
theorem exp_mul_major (ne : N ≠ 0) (p : 0 ≤ σ) : ∃ l, ∃ C ≥ 0, ∀ k (x : GA n E), exp (-σ * detPos x) * major N (k + l) x.1 ≤ C * major N k x.1 := by
  obtain ⟨B, o, b⟩ := exists_detNorm_le n E ne
  refine ⟨finrank ℚ E * n * ⌈σ⌉₊, B ^ ⌈σ⌉₊, by positivity, fun k x => ?_⟩
  by_cases h : Fits N x.1
  swap; · simp [major_eq_zero h]
  have := one_le_length x.1
  rw [major_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (major_nonneg ..)
  rw [mul_inv_le_iff₀ (by positivity), pow_mul, ← mul_pow, neg_mul_comm, mul_comm σ, Real.exp_mul, ← detNorm_eq_exp, ← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (detNorm_pos x).le (b x h) p).trans (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le o (one_le_pow₀ this)) (Nat.le_ceil σ))

variable (n E) in
theorem major_mul_tsum (big : finrank ℚ E < M) : ∃ C ≥ 0, ∀ x : GA n E,
    .ofReal (major 1 (n * n * M) x.1) * ∑' δ, ENNReal.ofReal (major 1 M (global δ * x).1) ≤ .ofReal (C * exp (n * detPos x)) := by
  obtain ⟨r, p, sub⟩ := exists_domain_subset E
  have I := ofReal_integral_eq_lintegral_ofReal (integrable_major_add (a := n) (b := n) one_ne_zero big) (.of_forall fun _ => major_nonneg ..)
  have P : 0 ≤ ∫ y : Fin n × Fin n → Adele E, major 1 M (of y.curry) := integral_nonneg fun _ => major_nonneg ..
  refine ⟨(1 + n * r) ^ (n * n * M) * ∫ y : Fin n × Fin n → Adele E, major 1 M (of y.curry), by positivity, fun x => ?_⟩
  by_cases h : Fits 1 x.1
  swap; · simp [major_eq_zero h]
  have o := one_le_length x.1
  let f (y : Fin n × Fin n → Adele E) := ENNReal.ofReal (major 1 M (of y.curry * x.1))
  have near (y) : f y ≤ .ofReal (((1 + n * r) * length x.1) ^ (n * n * M)) * ∫⁻ u, f (y + u) ∂cell E _ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (by simp) (lintegral_mono_ae (f := fun _ => f y) ?_)
    rw [cell_eq]
    filter_upwards [ae_restrict_mem (.univ_pi fun _ => measurableSet_domain)] with u m
    have c (i j) : (of u.curry * x.1) i j ∈ cube E (n * (r * length x.1)) := Volume.dot_mem_cube (fun _ => sub (m _ trivial)) fun l => by simpa using h.mem l j
    have e : of (y + u).curry * x.1 = of y.curry * x.1 + of u.curry * x.1 := Matrix.add_mul (of y.curry) (of u.curry) x.1
    simp only [f, e]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (major_le (by positivity) (fun k i j => by simpa using add_mem (k i j) (c i j).2) fun i j => ?_)
    grw [Matrix.add_apply, map_add, norm_add_le, (c i j).1]
    have : 0 ≤ n * r * length x.1 := by positivity
    nlinarith [norm_nonneg (arch ((of y.curry * x.1) i j))]
  have a : ∑' δ, ENNReal.ofReal (major 1 M (global δ * x).1) ≤ ∑' t, f (rat t) :=
    ENNReal.tsum_comp_le_tsum_of_injective (f := fun (δ : GL (Fin n) E) (p : Fin n × Fin n) => δ.1 p.1 p.2) (fun _ _ e => Units.ext (Matrix.ext fun i j => congrFun e (i, j))) fun t => f (rat t)
  have b : ∫⁻ y, f y = _ := (lintegral_congr fun y => by simp [f, Constant.smul_eq_flat]).trans
    (Constant.lintegral_levi ((1 : GA n E), x⁻¹) fun y => .ofReal (major 1 M (of y.curry)))
  grw [a, ENNReal.tsum_le_tsum fun t => near (rat t)]
  rw [ENNReal.tsum_mul_left, Constant.tsum_lintegral_cell, b, ← I, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (major_nonneg ..), h.major, show -2 * Constant.rho ((1 : GA n E), x⁻¹) = n * detPos x by simp [Constant.rho]; ring, mul_pow]
  apply le_of_eq; congr 1; field_simp

theorem tsum_global_mul (f : GA n E → ℝ≥0∞) (γ x) : ∑' δ, f (global δ * (global γ * x)) = ∑' δ, f (global δ * x) := by
  simpa only [Equiv.coe_mulRight, map_mul, mul_assoc] using (Equiv.mulRight γ).tsum_eq fun δ => f (global δ * x)

variable (n E) in
theorem tsum_major_one (l : n ≤ σ) : ∃ k, ∃ C ≥ 0, ∀ x : GA n E, ∑' δ, ENNReal.ofReal (major 1 k (global δ * x).1) ≤ .ofReal (C * exp (σ * detPos x)) := by
  obtain ⟨M, big⟩ := exists_gt (finrank ℚ E)
  obtain ⟨C, p, h⟩ := major_mul_tsum n E big
  obtain ⟨k, D, q, d⟩ := exp_mul_major n E one_ne_zero (sub_nonneg.2 l)
  refine ⟨M + n * n * M + k, D * C, by positivity, fun x => ?_⟩
  have e (δ) : ENNReal.ofReal (major 1 (M + n * n * M + k) (global δ * x).1) ≤
      .ofReal (D * exp ((σ - n) * detPos x)) * ((⨆ γ, .ofReal (major 1 (n * n * M) (global γ * x).1)) * .ofReal (major 1 M (global δ * x).1)) := by
    grw [← le_iSup _ δ, ← ENNReal.ofReal_mul (major_nonneg ..), ← ENNReal.ofReal_mul (by positivity), (le_inv_mul_iff₀ (Real.exp_pos _)).2 (d _ _)]
    rw [detPos_mul, detPos_global, zero_add, ← Real.exp_neg, neg_mul, neg_neg]
    by_cases f : Fits 1 (global δ * x).1
    · simp only [f.major, pow_add]; apply le_of_eq; congr 1; ring
    · simp only [major_eq_zero f, mul_zero, le_rfl]
  grw [ENNReal.tsum_le_tsum e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.iSup_mul]
  grw [iSup_le (a := ENNReal.ofReal (C * exp (n * detPos x))) fun γ => by
    simpa only [tsum_global_mul fun g => ENNReal.ofReal (major 1 M g.1), detPos_mul, detPos_global, zero_add] using h (global γ * x)]
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.exp_add, ← add_mul, sub_add_cancel]

variable (n E) in
theorem tsum_major (l : n ≤ σ) : ∃ k, ∃ C ≥ 0, ∀ N ≠ 0, ∀ x : GA n E,
    ∑' δ, ENNReal.ofReal (major N k (global δ * x).1) ≤ .ofReal (N ^ (n * n * k) * C * exp (σ * detPos x)) := by
  obtain ⟨k, C, p, h⟩ := tsum_major_one n E l
  refine ⟨k, C, p, fun N ne x => ?_⟩
  obtain ⟨γ, e⟩ := exists_times n E ne
  have (g : GA n E) : major N k g.1 ≤ N ^ (n * n * k) * major 1 k (global γ * g).1 := major_le N.cast_nonneg
    (fun f i j => by simpa only [e, Nat.cast_one, one_mul] using f i j) fun i j => by
      rw [e, norm_arch_nat_mul]; linarith [show (1 : ℝ) ≤ N from mod_cast ne.bot_lt]
  grw [mul_assoc (_ ^ _), ENNReal.ofReal_mul (by positivity), ← h]
  rw [← (Equiv.mulLeft γ).tsum_eq fun δ => ENNReal.ofReal (major 1 k (global δ * x).1), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun δ => ?_
  grw [this, ENNReal.ofReal_mul (by positivity), Equiv.coe_mulLeft, map_mul, mul_assoc (global γ)]

theorem integrable_major [NeZero n] (ne : N ≠ 0) (l : n < σ) : ∃ k, Integrable (fun x : GA n E => exp (-σ * detPos x) * major N k x.1) .haar := by
  obtain ⟨k, C, p, h⟩ := tsum_major n E le_rfl
  obtain ⟨j, D, q, d⟩ := tsum_major n E (σ := 2 * σ - n) (by linarith)
  have m : Measurable fun x : GA n E => exp (-σ * detPos x) * major N (max k j) x.1 :=
    (continuous_detPos.const_mul _).rexp.measurable.mul (measurable_major Units.continuous_val)
  refine ⟨max k j, m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => mul_nonneg (by positivity) (major_nonneg ..))).2 ?_⟩
  rw [← RamanujanBound.Change.lintegral_unfold m.ennreal_ofReal]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (Cusp.integrable_detPos (n := n) (E := E)
    ((Zeta.integrable_exp_neg_abs.comp_mul_left' (sub_pos.2 l).ne').const_mul (max (N ^ (n * n * k) * C) (N ^ (n * n * j) * D)))).lintegral_lt_top
  simp only [detPos_mul, detPos_global, zero_add, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.tsum_mul_left]
  obtain e | e := abs_choice ((σ - n) * detPos x) <;> rw [e]
  · grw [ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal (major_mono (le_max_left k j)), h N ne, ← le_max_left, ← ENNReal.ofReal_mul (by positivity)]
    rw [mul_left_comm, ← Real.exp_add]; apply le_of_eq; congr 3; ring
  · grw [ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal (major_mono (le_max_right k j)), d N ne, ← le_max_right, ← ENNReal.ofReal_mul (by positivity)]
    rw [mul_left_comm, ← Real.exp_add]; apply le_of_eq; congr 3; ring

variable (n E) in
theorem exists_tail [NeZero n] (ne : N ≠ 0) (R : ℝ) (K : ℕ) : ∃ k b, Integrable b .haar ∧ 0 ≤ b ∧ ∀ x g g' : GA n E, detPos x ≤ 0 → g' = g * x ∨ g = g' * x →
    exp (-R * detPos x) * major N k x.1 * height g ^ K ≤ b x * height g' ^ K := by
  obtain ⟨k, i⟩ := integrable_major (n := n) (E := E) ne (lt_add_one _)
  obtain ⟨l, C, p, c⟩ := exp_mul_major n E ne (abs_nonneg R)
  obtain ⟨A, h⟩ := height_mul_small n E
  refine ⟨k + A * K + l, _, i.const_mul (C * (2 * N) ^ (A * K)), fun x => by have := major_nonneg N k x.1; dsimp; positivity, fun x g g' s e => ?_⟩
  by_cases f : Fits N x.1
  swap; · simp [major_eq_zero f]
  have o := one_le_length x.1
  have u : (1 : ℝ) ≤ N := mod_cast ne.bot_lt
  replace h := h x N (2 * N * length x.1) (mod_cast ne) (by nlinarith) (fun i j => cube_mono (r := N * length x.1) (by nlinarith) (by simpa using f.mem i j))
    ((inv_le_one_of_one_le₀ (by nlinarith)).trans (by simpa [detNorm_eq_exp]))
  have b : height g ≤ (2 * N * length x.1) ^ A * height g' := by obtain rfl | rfl := e; exacts [(h _).2, (h _).1]
  have := height_pos g; have := major_nonneg N (k + A * K + l) x.1; have := major_nonneg N (k + A * K) x.1
  calc _ ≤ exp (-(n + 1) * detPos x) * (exp (-|R| * detPos x) * major N (k + A * K + l) x.1) * height g ^ K := by
        rw [← mul_assoc, ← Real.exp_add]; gcongr exp ?_ * _ * _; nlinarith [le_abs_self R, n.cast_nonneg (α := ℝ)]
    _ ≤ _ := by grw [c, b, major_add, mul_pow, ← pow_mul, mul_pow _ (length _)]; apply le_of_eq; field_simp

end Grand.Jacquet
