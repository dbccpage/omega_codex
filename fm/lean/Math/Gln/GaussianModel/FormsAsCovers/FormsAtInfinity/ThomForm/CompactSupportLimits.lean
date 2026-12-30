import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Diagonal
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.RapidlyDecreasingForms

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size by₁ Jet jet Bounds Frame Atlas FixedBy Same)
open Capelli (Mat Weights)
open scoped MatrixGroups

variable {n m κ : ℕ} {x : Point n} {R : ℝ} {ht : Mat n → ℝ}

theorem fixedBy_of {w : Point n → ExteriorFockSpace (Idx n)} {γ : SL(n, ℂ)} (h : ∀ x, rightF γ (w (rightAt γ x)) = w x) : FixedBy γ.1 w := fun x => by
  refine .trans ?_ (h x)
  rw [show Norm.translate γ.1 x = rightAt γ x from rfl]
  induction w (rightAt γ x) using ExteriorFockSpace.induction with
  | one => simp [rightF]
  | add _ _ a b => simp [a, b]
  | smul _ _ a => simp [a]
  | step a w h =>
    obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by obtain a | a := a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
    rw [rightF_wedge, Norm.subst_wedge, h]
    cases e <;> cases a <;> simp [by₁, Fintype.linearCombination_apply, idx, Norm.translateRescaleMatrix, Norm.block, onPeriods, Matrix.one_apply]

theorem mem_of_bounds (b : Bounds R x) : x ∈ dom n := ⟨norm_pos_iff.1 ((inv_pos.2 (two_pos.trans_le b.two)).trans_le b.p), b.det⟩

theorem exists_bounds (hx : x ∈ dom n) (α : x.2.2 ≠ 0) : ∃ R, Bounds R x := by
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ‖x‖, eventually_all.2 fun i => eventually_all.2 fun k =>
    eventually_ge_atTop ‖(Matrix.of x.1)⁻¹ i k‖, tendsto_inv_atTop_zero.eventually_le_const (norm_pos_iff.2 hx.1),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (norm_pos_iff.2 α)] with R a b c d e using ⟨a, b, hx.2, c, d, e⟩

theorem α_le (hx : x ∈ dom n) (g : ‖x.1‖ ≤ R) : ‖x.2.2‖ ≤ n * (len (βC · x) * R) :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg n.cast_nonneg (mul_nonneg (len_nonneg _) ((norm_nonneg _).trans g)))).2 fun k => by
    rw [← sum_βC_mul hx]
    exact (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_len (βC · x) i)
      ((norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ i).trans g))).trans (by simp)

theorem exists_scene' (n C : ℕ) : ∃ a : ℕ, ∀ {R S i δ} {x : Point n}, Bounds R x → Frame S x i (R ^ C) → 0 < δ →
    (‖yAt x‖ ≤ δ ^ 3 → (∀ e, Size S 1 (by₁ (dyCovector e x) exteriorUnit) (δ ^ 3)) → Scene S x (R ^ a) δ) ∧ (‖x.2.2‖ ≤ δ ^ 3 → Scene S x (R ^ a) (R ^ a * δ) ∧ rho x ≤ (R ^ a * δ) ^ 3) := by
  obtain ⟨a, pow⟩ := Norm.exists_pow (f := fun R => R ^ C + R + n * R + n * R ^ 2 + n * n * R ^ 2 +
    Fintype.card (Finset (Idx n)) * (2 * n * (n * R ^ 2) * R ^ C)) (by fun_prop)
  refine ⟨a, fun {R S i δ x} b f p => ?_⟩
  have hx := mem_of_bounds b
  have two := b.two
  have r : 0 < R := by linarith
  obtain ⟨g, p', α⟩ : ‖x.1‖ ≤ R ∧ ‖x.2.1‖ ≤ R ∧ ‖x.2.2‖ ≤ R := by simpa only [norm_prod_le_iff] using b.norm
  have split {u v w : ℝ} (h : u + v ≤ w) (a : 0 ≤ u) (b : 0 ≤ v) : u ≤ w ∧ v ≤ w := by constructor <;> linarith
  obtain ⟨l, l₅⟩ := split (pow R two) (by positivity) (by positivity)
  obtain ⟨l, l₄⟩ := split l (by positivity) (by positivity)
  obtain ⟨l, l₃⟩ := split l (by positivity) (by positivity)
  obtain ⟨l, l₂⟩ := split l (by positivity) (by positivity)
  obtain ⟨l₀, l₁⟩ := split l (by positivity) r.le
  have o : 1 ≤ R ^ a := by linarith
  have ρ : ‖x.2.2‖ ≤ R ^ a * rho x := by
    have := len_nonneg (βC · x); have := rho_nonneg x
    grw [α_le hx g, ← l₃, rho, ← b.p.trans ((pi_norm_le_iff_of_nonneg (len_nonneg _)).2 (le_len _))]; exact le_of_eq (by field_simp)
  have k {δ} : 0 < δ → ‖yAt x‖ ≤ δ ^ 3 → (∀ e, Size S 1 (by₁ (dyCovector e x) exteriorUnit) (δ ^ 3)) → Scene S x (R ^ a) δ := by
    refine Scene.mk ⟨o, ?_, i, f.ne, by linarith, fun a => (f.size a).of_le (mul_le_mul_of_nonneg_left l₀ (Norm.unitOf_nonneg a))⟩ hx
      (pos_of_mul_pos_right ((Real.exp_pos _).trans_le (b.α.trans ρ)) (by linarith))
      (by rw [mul_min_of_nonneg _ _ (by linarith)]; exact le_min (by linarith) ρ)
    rintro (j | j)
    · simpa [coframe, Capelli.single_apply, apply_ite norm]
    · simpa [coframe] using (sum_le_sum fun i (_ : i ∈ univ) => b.inv j i).trans (le_trans (by simp) l₂)
  have β (i) : ‖βC i x‖ ≤ n * (‖x.2.2‖ * R) := by
    simpa [βC] using norm_sum_le_of_le univ fun k _ => norm_mul_le_of_le (norm_le_pi_norm x.2.2 k) (b.inv k i)
  refine ⟨k p, fun d => ?_⟩
  replace d : R ^ a * ‖x.2.2‖ ≤ (R ^ a * δ) ^ 3 := by rw [mul_pow]; gcongr 1; exact le_self_pow₀ o three_ne_zero
  refine .symm ⟨le_trans ?_ d, k (by positivity) (le_trans ?_ d) fun e => ?_⟩
  · have := len_nonneg x.2.1
    grw [rho, len_le (βC · x), len_le x.2.1, p', (pi_norm_le_iff_of_nonneg (by positivity)).2 β, ← l₄]
    exact le_of_eq (by linear_combination n * ‖x.2.2‖ * R ^ 2 * Real.mul_self_sqrt n.cast_nonneg)
  · grw [yAt_eq, norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (β i) ((norm_le_pi_norm _ i).trans p'), ← l₄]; simp; linarith
  have h : IsHorizontalForm 1 (wedgeDy e (oneForm : Forms n)) := (IsDifferentialOfDegree.id.hor (good_leaf (k := 0) good_one _)).isHorizontalForm_wedgeDy e
  rw [← oneForm_apply hx, ← dY_eq_dyCovector]
  refine (f.form (c := 2 * n * (n * R ^ 2 * ‖x.2.2‖)) (h.radial x) (h.1 x) fun s => ?_).of_le (le_trans (by grw [← l₅]; exact le_of_eq (by ring)) d)
  have u : 0 ≤ ∏ a ∈ s, Norm.unitOf x a := prod_nonneg fun a _ => Norm.unitOf_nonneg a
  grw [wedgeDy, wedgeOp_apply, oneForm_apply hx, Finset.sum_apply, norm_sum_le, sum_mul]
  refine (sum_le_sum (g := fun _ => n * R ^ 2 * ‖x.2.2‖) fun a _ => ?_).trans (by simp [two_mul])
  rcases eq_or_ne s {idx e a} with rfl | z
  · rcases a with j | j
    · have : ‖βC j x‖ ≤ n * R ^ 2 * ‖x.2.2‖ := by grw [β, ← le_self_pow₀ (by linarith : 1 ≤ R) two_ne_zero]; linarith
      cases e <;> simpa [ExteriorFockSpace.wedge_apply, sortSign, exteriorUnit, idx, Norm.unitOf]
    · have := mul_le_mul_of_nonneg_right (norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (b.inv j i) ((norm_le_pi_norm _ i).trans p')) (norm_nonneg x.2.2)
      rw [Pi.smul_apply, norm_smul, norm_tw]
      cases e <;> simpa [ExteriorFockSpace.wedge_apply, sortSign, exteriorUnit, idx, Norm.unitOf, sq] using this
  · have : wedge (idx e a) exteriorUnit s = 0 := by simp +contextual [ExteriorFockSpace.wedge_apply, exteriorUnit, erase_eq_empty_iff, z]; rintro m rfl; simp at m
    simp [this]; positivity

theorem exists_scene (n C : ℕ) : ∃ a : ℕ, ∀ {R S i δ} {x : Point n}, Bounds R x → Frame S x i (R ^ C) → 0 < δ →
    (‖yAt x‖ ≤ δ ^ 3 → (∀ e, Size S 1 (by₁ (dyCovector e x) exteriorUnit) (δ ^ 3)) → Scene S x (R ^ a) δ) ∧ (‖x.2.2‖ ≤ δ ^ 3 → Scene S x (R ^ a) (R ^ a * δ)) :=
  (exists_scene' n C).imp fun _ h _ _ _ _ _ b f p => (h b f p).imp_right fun k l => (k l).1

variable {P : Type} {Y : Tests.Space P} {F : Norm.Fibre Y} {A : Atlas n F} {y₀ : ℝ}

theorem FaintJet.jetLE {ι : Type} {c : ι → ℝ} {w} (h : FaintJet ht κ (2 * m) c w) (p : ∀ i g, 0 ≤ c i * ht g) (M) : ∃ C ≥ 0, ∀ i x Q δ,
    Scene (A.short x) x Q δ → size x ≤ M → A.JetLE x m (w i x) (C * Q ^ (8 * n + 2 * m + 2) * (c i * ht x.1 / bulk x ^ κ * δ)) := by
  choose C l using fun k => h k M
  obtain ⟨D, z, d⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (C k))).exists
  refine ⟨D * Fintype.card (Finset (Idx n)), by positivity, fun i x Q δ s g => ?_⟩
  have k (k) := (l k i _ x Q δ s g).of_le (d := D * Fintype.card (Finset (Idx n)) * Q ^ (8 * n + 2 * m + 2) * (c i * ht x.1 / bulk x ^ κ * δ)) (by
    have := s.one; have := s.small; have := one_le_bulk x; have := p i x.1
    grw [loss, d k, pow_le_pow_right₀ s.one (show 8 * n + (2 * m + partDeg k) ≤ 8 * n + 2 * m + 2 by fin_cases k <;> simp [partDeg] <;> omega)]
    exact le_of_eq (by ring))
  exact ⟨k 0, k 1, k 2, k 3⟩

def Reduces (Γ : Subgroup SL(n, ℂ)) (ht : Mat n → ℝ) (a : ℕ) : Prop := ∀ M : ℝ, ∃ C : ℝ, ∀ x ∈ dom n, size x ≤ M → ∃ γ ∈ Γ, ∃ R ≥ 1,
  ‖(rightAt γ x).1‖ ≤ R ∧ (∀ i k, ‖(Matrix.of (rightAt γ x).1)⁻¹ i k‖ ≤ R) ∧ ht (rightAt γ x).1 * R ^ a ≤ C

theorem Reduces.label {Γ a} (h : Reduces Γ ht a) (p : ∀ g, 0 ≤ ht g) (M : ℝ) : ∃ C, ∀ x ∈ dom n, x.2.2 ≠ 0 →
    2 + ‖detAt x‖ + ‖detAt x‖⁻¹ + ‖yAt x‖ ≤ M → ∃ y R, Same Γ x y ∧ Bounds R y ∧ size y ≤ M ∧
      ∃ δ > 0, ‖y.2.2‖ = δ ^ 3 ∧ ht y.1 / bulk y ^ a * min 1 δ * R ^ a ≤ C := by
  obtain ⟨C, h⟩ := h M
  refine ⟨C * (n + 3) ^ a * (a.factorial * Real.exp 1), fun x hx α l => ?_⟩
  have q := norm_pos_iff.2 hx.1
  have u : ‖(‖x.2.1‖ : ℂ)⁻¹ * ‖x.2.1‖‖ = 1 := by simp [q.ne']
  obtain ⟨v, e⟩ : ∃ v, rescale (‖x.2.1‖ : ℂ)⁻¹ ‖x.2.1‖ x = v := ⟨_, rfl⟩
  have same {γ} (m : γ ∈ Γ) : Same Γ x (rightAt γ v) := ⟨γ, m, _, _, u, by
    subst e; ext <;> simp [rescale, rightAt, Norm.translate, Matrix.vecMul, dotProduct, mul_sum, mul_assoc]⟩
  have one : ‖v.2.1‖ = 1 := by simp [← e, rescale, norm_smul, q.ne']
  have s : size v ≤ M := by
    rw [← size_right 1, size, (same (one_mem _)).base.1, (same (one_mem _)).base.2]; simp only [rightAt_p, one]; linarith
  have m : v ∈ dom n := ⟨norm_ne_zero_iff.1 (by simp [one]), e ▸ hx.2⟩
  obtain ⟨γ, i, R, r, g, inv, c⟩ := h v m s
  have ρ : 0 < rho (rightAt γ v) := by
    rw [show rho (rightAt γ v) = rho v by simp [rho], ← e, rho_rescale, u, one_mul]
    exact mul_pos (len_pos fun z => α (funext fun k => by simp [← sum_βC_mul hx, congrFun z])) (len_pos hx.1)
  rw [← size_right γ] at s; rw [← rightAt_mem γ] at m; rw [← rightAt_p γ] at one
  replace same := same i
  generalize rightAt γ v = y at *
  replace α : 0 < ‖y.2.2‖ := norm_pos_iff.2 fun z => by simp [rho, βC, z, len] at ρ
  obtain ⟨t, ht'⟩ : ∃ t, ‖y.2.2‖ = Real.exp (-t) ^ 3 := ⟨-(Real.log ‖y.2.2‖ / 3), by rw [← Real.exp_nat_mul]; simp [mul_div_cancel₀, Real.exp_log α]⟩
  have b := one_le_bulk y
  have o := le_max_left 1 t
  have big : (n + 3) * R * bulk y ≤ (n + 3) * R * bulk y * max 1 t := le_mul_of_one_le_right (by positivity) o
  have three : 3 * R ≤ (n + 3) * R * bulk y := by grw [← b]; nlinarith [n.cast_nonneg (α := ℝ)]
  refine ⟨y, (n + 3) * R * bulk y * max 1 t, same, ⟨by linarith, ?_, m.2, fun i k => by linarith [inv i k], (inv_le_one_of_one_le₀ (by linarith)).trans one.ge, ?_⟩,
    s, _, Real.exp_pos _, ht', ?_⟩
  · have : len (βC · y) ≤ bulk y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [show bulk y = 1 + ∑ i, ‖βC i y‖ ^ 2 from rfl]⟩
    refine norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, le_trans ?_ big⟩⟩
    grw [α_le m g, this]; nlinarith
  · rw [ht', ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [le_max_right 1 t]
  have : min 1 (Real.exp (-t)) * max 1 t ^ a ≤ a.factorial * Real.exp 1 := by
    grw [(div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp _ (zero_le_one.trans o) a), mul_left_comm]; gcongr
    rcases max_choice 1 t with h | h <;> rw [h]
    · exact mul_le_of_le_one_left (by positivity) (min_le_left ..)
    · grw [min_le_right]; simp [← Real.exp_add]
  have := p y.1
  grw [← c, ← ‹_ ≤ a.factorial * Real.exp 1›]; simp only [mul_pow]; exact le_of_eq (by field_simp)

def Inside (A : Atlas n F) (y₀ : ℝ) (Z : P → ℝ) : Prop :=
  ∃ M y₁, 0 ≤ y₁ ∧ y₁ < y₀ ∧ ∀ x ∈ A.points Z, ‖yAt x‖ ≤ y₁ ∧ 2 + ‖detAt x‖ + ‖detAt x‖⁻¹ + ‖yAt x‖ ≤ M

def Dims (A : Atlas n F) (ht : Mat n → ℝ) (κ m : ℕ) (c : ℕ → ℝ) (w : ℕ → Point n → Jet n) : Prop := ∀ M, ∃ C ≥ 0, ∀ i x Q δ,
  Scene (A.short x) x Q δ ∧ rho x ≤ δ ^ 3 → size x ≤ M → A.JetLE x m (w i x) (C * Q ^ (8 * n + 2 * m + 2) * (c i * ht x.1 / bulk x ^ κ * δ))

theorem limit_of_regular_of_dims (h : A.WeakAtlasBound y₀) (m : ℕ) : ∀ᶠ a in atTop, ∀ {ht : Mat n → ℝ} {f Z η} {w : ℕ → _}, (∀ g, 0 ≤ ht g) → Reduces A.Γ ht a → Inside A y₀ Z →
    (∀ γ ∈ A.Γ, Fixes γ f) → (∀ j, Regular f (2 * m) (w j)) → Dims A ht a m 1 (jet <| w ·) →
    Dims A ht a m scale (fun j => η - jet (w j)) → A.Limit Z m η := by
  obtain ⟨k, frame⟩ := h.frame
  obtain ⟨b, scene⟩ := exists_scene' n k
  obtain ⟨c, limit⟩ := h.limit'
  filter_upwards [eventually_ge_atTop (b * (8 * n + 2 * m + 2) + b + 1 + c)] with a ha ht f Z η w p red ⟨M, y₁, y0, lt, ins⟩ fix reg fa fb
  have dm {x} (o : x ∈ A.Ω) : x ∈ dom n := ⟨(A.ne o).1, (A.ne o).2.2⟩
  have sm (j x) (o : x ∈ A.Ω) := (reg j).smooth x (dm o)
    (mul_pos (len_pos fun z => (A.ne o).2.1 (funext fun k => by simp [← sum_βC_mul (dm o), congrFun z])) (len_pos (dm o).1))
  have fx (j γ) (m : γ ∈ A.Γ) := fixedBy_of ((reg j).fixed γ (fix γ m))
  obtain ⟨E, label⟩ := red.label p M
  have key {e : ℕ → ℝ} {v} (q : ∀ j, 0 ≤ e j) (f : Dims A ht a m e v) : ∃ C ≥ 0, ∀ x ∈ A.points Z, ∃ y R, Same A.Γ x y ∧ Bounds R y ∧ y ∈ A.Ω ∧
      ∀ j, A.JetLE y m (v j y) (e j * (C / R ^ c)) := by
    obtain ⟨C, C0, l⟩ := f M
    refine ⟨C * |E|, by positivity, fun x z => ?_⟩
    obtain ⟨y, R, same, B, s, δ, d, α, le⟩ := label x (dm z.1) (A.ne z.1).2.1 (ins x z).2
    have o : y ∈ A.Ω := h.mem (mem_of_bounds B).1 (norm_pos_iff.1 (α ▸ pow_pos d 3)) B.det (same.base.2 ▸ (ins x z).1.trans_lt lt)
    obtain ⟨i, fr⟩ := frame R y o B
    refine ⟨y, R, same, B, o, fun j => (l j y _ _ ((scene B fr d).2 α.le) s).congr rfl ?_⟩
    have r := B.two; have := q j; have := p y.1; have := one_le_bulk y
    have : δ ≤ R * min 1 δ := by
      rcases le_total 1 δ with u | u
      · simpa [u] using (le_self_pow₀ u three_ne_zero).trans (α ▸ (norm_snd_le y.2).trans ((norm_snd_le y).trans B.norm))
      · rw [min_eq_right u]; nlinarith
    have t0 : 0 ≤ min 1 δ := by positivity
    generalize min 1 δ = t at *
    grw [this, ← le_abs_self E, ← le, ← pow_le_pow_right₀ (one_le_two.trans r) ha]; generalize bulk y ^ a = u; exact le_of_eq (by field_simp; ring)
  refine Atlas.limit_of_near fun ε e => ?_
  obtain ⟨C, C0, near⟩ := key (fun j => (scale_pos j).le) fb
  have zero (C : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ j in atTop, scale j * C ≤ ε :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).eventually_le_const (by simpa)
  obtain ⟨j, small⟩ := (zero C (div_pos e three_pos)).exists
  refine ⟨jet (w j), limit (δ := (|M| + 1)⁻¹) (by positivity) y0 lt (fun x z => ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 (dm z.1).2) ?_, (ins x z).1⟩)
    (sm j) (reg j).leaf (reg j).degree (fx j) ?_, fun x z => ?_⟩
  · linarith [(ins x z).2, le_abs_self M, norm_nonneg (detAt x), norm_nonneg (yAt x)]
  · refine (key (by simp) fa).imp fun C k x z => ?_
    obtain ⟨y, R, s, B, -, l⟩ := k.2 x z
    obtain ⟨l₀, l₁, l₂, l₃⟩ := (l j).congr rfl (one_mul _).le
    exact ⟨y, R, s, B, l₀, l₁, l₂, l₃⟩
  obtain ⟨y, R, same, B, o, l⟩ := near x z
  obtain ⟨T, bx⟩ := exists_bounds (dm z.1) (A.ne z.1).2.1
  obtain ⟨i, fr⟩ := frame T x z.1 bx
  obtain ⟨D, -, d⟩ := fb (size x)
  obtain ⟨D, d⟩ : ∃ D, ∀ j, A.JetLE x m (η x - jet (w j) x) (scale j * D) :=
    ⟨D * (T ^ b) ^ (8 * n + 2 * m + 2) * (ht x.1 / bulk x ^ a * (T ^ b * T)), fun j => (d j x _ _ ((scene bx fr (two_pos.trans_le bx.two)).2
      ((norm_snd_le x.2).trans ((norm_snd_le x).trans (bx.norm.trans (le_self_pow₀ (one_le_two.trans bx.two) three_ne_zero))))) le_rfl).congr
        rfl (le_of_eq (by ring))⟩
  obtain ⟨i, s₁, s₂⟩ := ((zero C (div_pos e three_pos)).and (zero D (div_pos e three_pos))).exists
  have u : C / R ^ c ≤ C := div_le_self C0 (one_le_pow₀ (one_le_two.trans B.two))
  have js {x} (o : x ∈ A.Ω) : jet (w i - w j) x = jet (w i) x - jet (w j) x := by
    obtain ⟨u, a, b⟩ := Norm.exists_global (A.isOpen.mem_nhds o) (sm i)
    obtain ⟨v, c, d⟩ := Norm.exists_global (A.isOpen.mem_nhds o) (sm j)
    have k {u w} (s : Smooth u) (e : u =ᶠ[𝓝 x] w) : w =ᶠ[𝓝 x] Forms.of u s :=
      e.symm.trans (eventually_of_mem (isOpen_dom.mem_nhds (dm o)) fun _ m => (Forms.of_apply m).symm)
    replace b := k (fun _ _ => a.contDiffAt) b; replace d := k (fun _ _ => c.contDiffAt) d
    have t (k) : part k (jet (w i - w j) x) = part k (jet (w i) x - jet (w j) x) := by
      rw [part_sub, part_jet (dm o) b, part_jet (dm o) d, ← Forms.sub_apply, ← map_sub]; exact part_jet (dm o) (b.sub d) k
    exact Prod.ext (t 0) (Prod.ext (t 1) (Prod.ext (t 2) (t 3)))
  obtain ⟨l₀, l₁, l₂, l₃⟩ := ((l j).sub (l i)).congr ((js o).trans (by simp)) le_rfl
  refine ((d i).add (Atlas.Small.same (u := w i - w j) ⟨l₀, l₁, l₂, l₃⟩ same ⟨fun c d e p q x s => ?_, fun x => ?_, fun x => ?_⟩
    (fun γ m x => by simp [fx _ γ m x]) (Norm.exists_global (A.isOpen.mem_nhds o) fun x o => (sm i x o).sub (sm j x o))).jetLE).congr
    (by simp [js z.1]) (by nlinarith [scale_pos i, scale_pos j])
  · simp only [Pi.sub_apply, mul_sub, (reg _).leaf.invariant c d e p q]
  all_goals simp only [Pi.sub_apply, map_sub, smul_sub, sum_sub_distrib, (reg _).leaf.hol, (reg _).leaf.anti, sub_self]

theorem limit_of_regular_of_faintJet (h : A.WeakAtlasBound y₀) (m : ℕ) : ∀ᶠ a in atTop, ∀ {ht : Mat n → ℝ} {f Z η} {w : ℕ → _}, (∀ g, 0 ≤ ht g) → Reduces A.Γ ht a → Inside A y₀ Z →
    (∀ γ ∈ A.Γ, Fixes γ f) → (∀ j, Regular f (2 * m) (w j)) → FaintJet ht a (2 * m) 1 (jet <| w ·) →
    FaintJet ht a (2 * m) scale (fun j => η - jet (w j)) → A.Limit Z m η := by
  have k {ht a c w} (p : ∀ i g, 0 ≤ c i * ht g) (f : FaintJet ht a (2 * m) c w) : Dims A ht a m c w :=
    fun M => (f.jetLE (A := A) p M).imp fun _ l => ⟨l.1, fun i x Q δ s => l.2 i x Q δ s.1⟩
  exact (limit_of_regular_of_dims h m).mono fun _ l _ _ _ _ _ p r i f g a b =>
    l p r i f g (k (by simpa using p) a) (k (fun j g => mul_nonneg (scale_pos j).le (p g)) b)

theorem IsDiagonal.jetLE {f T ω} (d : IsDiagonal ht κ f T ω) (h : A.WeakAtlasBound y₀) (p : ∀ g, 0 < ht g) (fix : ∀ γ ∈ A.Γ, Fixes γ f) (M) :
    ∃ C ≥ 0, ∀ x ∈ A.Ω, ∀ y ∈ A.Ω, Same A.Γ x y → ∀ Q δ, Scene (A.short y) y Q δ → size y ≤ M →
      A.JetLE x (n - 1) (ω x - tubeJet T f x) (C * Q ^ (8 * n + 2 * (n - 1) + 2) * (ht y.1 / bulk y ^ κ * δ)) := by
  obtain ⟨w, reg, fa, fb⟩ := d.limit
  obtain ⟨C, C0, l⟩ := fa.jetLE (A := A) (fun _ g => by simpa using (p g).le) M
  refine ⟨C + 1, by positivity, fun x hx y hy same Q δ s g => ?_⟩
  obtain ⟨k, frame⟩ := h.frame
  obtain ⟨b, scene⟩ := exists_scene n k
  replace scene {x} (o : x ∈ A.Ω) : ∃ Q δ, Scene (A.short x) x Q δ := by
    obtain ⟨R, r⟩ := exists_bounds ⟨(A.ne o).1, (A.ne o).2.2⟩ (A.ne o).2.1
    exact (frame R x o r).elim fun _ fr => ⟨_, _, (scene r fr (two_pos.trans_le r.two)).2
      ((norm_snd_le x.2).trans ((norm_snd_le x).trans (r.norm.trans (le_self_pow₀ (one_le_two.trans r.two) three_ne_zero))))⟩
  obtain ⟨D, -, tail⟩ := fb.jetLE (A := A) (fun j g => (mul_pos (scale_pos j) (p g)).le) (size x)
  obtain ⟨R, ε, t⟩ := scene hx
  obtain ⟨j, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_const
    (D * R ^ (8 * n + 2 * (n - 1) + 2) * (ht x.1 / bulk x ^ κ * ε))).eventually_le_const (u := Q ^ (8 * n + 2 * (n - 1) + 2) * (ht y.1 / bulk y ^ κ * δ))
    (by have := s.one; have := s.small; have := p y.1; have := one_le_bulk y; rw [zero_mul]; positivity)).exists
  obtain ⟨l₀, l₁, l₂, l₃⟩ := l j y Q δ s g
  refine ((tail j x R ε t le_rfl).add (Atlas.Small.same (u := w j) ⟨l₀, l₁, l₂, l₃⟩ same (reg j).leaf (fun γ m => fixedBy_of ((reg j).fixed γ (fix γ m)))
    (Norm.exists_global (A.isOpen.mem_nhds hy) fun x o => have ⟨_, _, s⟩ := scene o; (reg j).smooth x s.mem s.pos)).jetLE).congr (by simp) ?_
  simp only [scale, Pi.one_apply, one_mul, mul_div_assoc]; linarith

theorem diagonal_limit (h : A.WeakAtlasBound y₀) : ∀ᶠ a in atTop, ∀ {ht : Mat n → ℝ} {f Z T ω}, (∀ g, 0 ≤ ht g) → Reduces A.Γ ht a → Inside A y₀ Z →
    (∀ γ ∈ A.Γ, Fixes γ f) → IsDiagonal ht a f T ω → A.Limit Z (n - 1) (ω - tubeJet T f) :=
  (limit_of_regular_of_faintJet h (n - 1)).mono fun _ k _ _ _ _ _ p r i f d => d.limit.elim fun _ w => k p r i f w.1 w.2.1 w.2.2

end FormsAsCovers.Infinity.Thom
