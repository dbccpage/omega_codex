import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CoefficientBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Tube

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size by₁)
open Capelli (Mat leafForms)
open scoped MatrixGroups

variable {n d κ N : ℕ} {ι : Type} {x : Point n} {D : FormOperator n} {U : Forms n} {Q δ T : ℝ} {S : Set (Idx n → ℂ)} {ht : Mat n → ℝ} {c : ι → ℝ}

structure Scene (S : Set (Idx n → ℂ)) (x : Point n) (Q δ : ℝ) : Prop extends Fits S x Q where
  mem : x ∈ dom n
  pos : 0 < rho x
  α : ‖x.2.2‖ ≤ Q * min 1 (rho x)
  small : 0 < δ
  y : ‖yAt x‖ ≤ δ ^ 3
  dy (e) : Size S 1 (by₁ (dyCovector e x) exteriorUnit) (δ ^ 3)

def Faint (ht : Mat n → ℝ) (κ d : ℕ) (c : ι → ℝ) (w : ι → Point n → ExteriorFockSpace (Idx n)) : Prop :=
  ∀ M, ∃ C, ∀ i S x Q δ, Scene S x Q δ → size x ≤ M → Size S d (w i x) (C * (loss n d Q * (c i * ht x.1 / bulk x ^ κ) * δ))

theorem Fits.loss_pos (f : Fits S x Q) (d) : 0 < loss n d Q := by have := f.one; unfold loss; positivity

theorem Fits.mono (f : Fits S x Q) (l : Q ≤ T) : Fits S x T := ⟨f.one.trans l, fun a => (f.inv a).trans l,
  f.frame.imp fun _ k => ⟨k.ne, k.nonneg.trans l, fun a => (k.size a).of_le (mul_le_mul_of_nonneg_left l (Norm.unitOf_nonneg a))⟩⟩

theorem Faint.add {v w : ι → Point n → ExteriorFockSpace (Idx n)} (a : Faint ht κ d c v) (b : Faint ht κ d c w) : Faint ht κ d c fun i x => v i x + w i x := fun M => by
  obtain ⟨C, a⟩ := a M; obtain ⟨D, b⟩ := b M
  exact ⟨C + D, fun i S x Q δ s l => add_mul C D _ ▸ (a i S x Q δ s l).plus (b i S x Q δ s l)⟩

theorem Fits.limit (f : Fits S x Q) {U : ℕ → Forms n} {w a b} (h : ∀ j, IsHorizontalForm d (U j)) (t : Tendsto (U · x) atTop (𝓝 w))
    (s : ∀ j, Size S d (U j x) a) (l : a < b) : Size S d w b := by
  obtain ⟨i, F⟩ := f.frame
  let g (v : ExteriorFockSpace (Idx n)) := ∑ s, ‖(w - v) s‖ * ∏ a ∈ s, Norm.unitOf x a
  have k : Continuous fun v => Fintype.card (Finset (Idx n)) * (g v * Q ^ d) + a := by fun_prop
  obtain ⟨j, m⟩ := (((k.tendsto w).comp t).eventually_le_const (u := b) (by simpa [g])).exists
  refine sub_add_cancel w (U j x) ▸ ((F.form (c := g (U j x)) (fun e => ?_) (fun s z => ?_) fun s => ?_).plus (s j)).of_le m
  · rw [map_sub, (h j).radial, sub_zero]
    exact tendsto_nhds_unique (((Norm.radial x e).continuous_of_finiteDimensional.tendsto w).comp t) (by simp [Function.comp_def, (h _).radial])
  · rw [Pi.sub_apply, (h j).1 x s z, sub_zero]
    exact tendsto_nhds_unique (t.apply_nhds s) (by simp [(h _).1 x s z])
  · exact single_le_sum (f := fun s => ‖(w - U j x) s‖ * ∏ a ∈ s, Norm.unitOf x a)
      (fun s _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun a _ => Norm.unitOf_nonneg a)) (mem_univ s)

theorem Faint.limit {U : ι × ℕ → Forms n} {w : ι → Point n → ExteriorFockSpace (Idx n)} (f : Faint ht κ d (c ·.1) fun a => U a) (h : ∀ a, IsHorizontalForm d (U a)) (p : ∀ g, 0 < ht g)
    (q : ∀ i, 0 < c i) (t : ∀ i, ∀ x ∈ dom n, Tendsto (fun j => U (i, j) x) atTop (𝓝 (w i x))) : Faint ht κ d c w := fun M =>
  (f M).elim fun C a => ⟨C + 1, fun i S x Q δ s l => s.limit (fun _ => h _) (t i x s.mem) (fun j => a (i, j) S x Q δ s l)
    (mul_lt_mul_of_pos_right (lt_add_one C) (by have := s.loss_pos d; have := s.small; have := p x.1; have := q i; have := one_le_bulk x; positivity))⟩

theorem enough_faint (n κ : ℕ) (z : d ≠ 0) : ∀ᶠ N in enough n, ∀ {ι : Type} {ht : Mat n → ℝ} {c : ι → ℝ} {U : ι → Forms n}, (∀ i g, 0 ≤ c i * ht g) →
    N ⊆ (under (fun i g => c i * ht g) U : Set _) → (∀ i, IsHorizontalForm d (U i)) → ∀ M, ∃ C ≥ 0, ∀ i S x Q δ, Scene S x Q δ → size x ≤ M →
      value (drop x) (U i) = 0 ∨ 1 ≤ √n * ‖yAt x‖ → Size S d (U i x) (C * (loss n d Q * (c i * ht x.1 / bulk x ^ κ) * δ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero z
  filter_upwards [enough_size n d κ] with N k ι ht c U p u h M
  obtain ⟨C, C0, k⟩ := k p u M
  refine ⟨2 * C, by positivity, fun i S x Q δ s l v => ?_⟩
  replace k := @k i (U i) S Q 1 (δ ^ 3) x s.mem l one_pos (h i) (by simp) v
  rw [show zoom 1 x = x by simp [zoom_apply]] at k
  have := s.loss_pos (d + 1); have := p i x.1; have := one_le_bulk x; have q := s.small
  have : min 1 (‖yAt x‖ + δ ^ 3 / 1) ≤ 2 * δ := min_le_iff.2 ((le_total 1 δ).imp (by intro; linarith) fun l => by
    linarith [s.y, pow_le_of_le_one q.le l three_ne_zero])
  exact (k s.toFits (s.α.trans (mul_le_of_le_one_right (zero_le_one.trans s.one) (min_le_left ..))).ge s.dy).of_le (by grw [this]; linarith)

inductive IsDifferentialOfDegree : ℕ → FormOperator n → Prop
  | id : IsDifferentialOfDegree 0 1
  | one : IsDifferentialOfDegree 1 d₁
  | two : IsDifferentialOfDegree 1 d₂
  | both : IsDifferentialOfDegree 2 (d₁ * d₂)

theorem IsDifferentialOfDegree.keeps {e} {P : (ι → Forms n) → Prop} {U} (h : IsDifferentialOfDegree e D) (k : ∀ U, P U → P (d₁ <| U ·) ∧ P (d₂ <| U ·)) (u : P U) : P (D <| U ·) := by
  cases h; exacts [u, (k U u).1, (k U u).2, (k _ (k U u).2).1]

theorem IsDifferentialOfDegree.mem {e} (h : IsDifferentialOfDegree e D) : D ∈ ops n := by cases h; exacts [one_mem _, d₁_mem, d₂_mem, mul_mem d₁_mem d₂_mem]

theorem IsDifferentialOfDegree.hor {e} (h : IsDifferentialOfDegree e D) (u : U ∈ leafForms n d) : IsHorizontalForm (d + e) (D U) := by
  have l := isLeafForm_iff.1 u.1
  cases h
  exacts [⟨u.2, l.2⟩, ⟨IsDegree.d₁ u.2, (d₁_onLeaf l).2⟩, ⟨IsDegree.d₂ u.2, (d₂_onLeaf l).2⟩, ⟨(IsDegree.d₂ u.2).d₁, (d₁_onLeaf (d₂_onLeaf l)).2⟩]

def Confined (T : ℝ) (U : Forms n) : Prop := ∀ x ∈ dom n, yAt x = 0 → T < rho x → value x U = 0

theorem Confined.dd [NeZero n] {e X} (h : Confined T U) (p : 0 ≤ T) (i : ∀ {b V}, V ∈ ideal n b 0 → dd e X V ∈ ideal n b 0) : Confined T (dd e X U) := by
  intro x hx y l
  let k : Coef n := .of (fun x => expNegInvGlue (rho x ^ 2 - T ^ 2))
    (smooth_comp (F := fun t => expNegInvGlue (t - T ^ 2)) rho_sq fun _ _ => by fun_prop)
  have a (x) : k x = expNegInvGlue (rho x ^ 2 - T ^ 2) := rfl
  have m (x) (k) (V : Forms n) : value x (mul k V) = k x • value x V := by simp [value_eq]
  have z (j : Coef n) := value_of_mem (i (mem_ideal (W := mul j (mul k U)) hx.2 fun x hx _ y => by
    rcases le_or_gt (rho x) T with l | l
    · simp [m, a, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ (rho_nonneg x) l 2))]
    · simp [m, h x hx y l])) y
  have w (V : Forms n) (v) : wirtingerDeriv e (mul k V) x v = _ := wirtingerDeriv_smul (k.smooth.diff hx) (V.smooth.diff hx) e v
  have : k x ^ 2 • value x (Newton.dd e X U) = (2 * k x) • value x (Newton.dd e X (mul 1 (mul k U))) - value x (Newton.dd e X (mul k (mul k U))) := by
    simp only [value_eq, differential_apply₂ _ _ _ hx, map_one, Module.End.one_apply, w, mul_apply, map_sum, smul_sum, ← sum_sub_distrib, map_add, map_smul]
    exact sum_congr rfl fun _ _ => by module
  rw [z, z] at this
  simpa [a, (pow_lt_pow_left₀ l p two_ne_zero).not_ge] using this

theorem Confined.drop (h : Confined T U) (hx : x ∈ dom n) (l : T + 1 < rho x) : value (drop x) U = 0 ∨ 1 ≤ √n * ‖yAt x‖ :=
  or_iff_not_imp_right.2 fun z => h (Thom.drop x) hx (yAt_drop hx) (by linarith [rho_le_drop hx])

structure Tubular (ht : Mat n → ℝ) (T : ℝ) (c : ℕ → ℝ) (V : ℕ → Forms n) : Prop where
  nonneg : 0 ≤ T
  bdd : Bdd (dom n) (fun a : SL(n, ℂ) × ℕ => (ht fun i j => a.1 i j) * c a.2) fun a => right a.1 (dil (scale a.2) (V a.2))
  confined (M) : Confined T (dil (scale M) (V M))

theorem Tubular.op [NeZero n] {e c V} (h : Tubular ht T c V) (d : IsDifferentialOfDegree e D) : Tubular ht T c (D <| V ·) := by
  refine d.keeps (fun V h => ?_) h
  have k (e e') (z : ℂ) : Tubular ht T c fun M => del e (V M) + z • theta e' (V M) := by
    have r {B : FormOperator n} (b : B ∈ ops n) (γ V) : right γ (B V) = B (right γ V) := LinearMap.congr_fun (right_ops γ b) V
    refine ⟨h.nonneg, ((h.bdd.op (ops_le (del_mem e))).add (((h.bdd.op (ops_le (Subalgebra.smul_mem _ (theta_mem e') z))).scale (scale ·.2)).index id 1
      fun a => ?_)).congr fun a x _ => ?_, fun M x hx y l => ?_⟩
    · rw [abs_mul, id]; exact mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg (scale_pos _).le (scale_mem _).2) (abs_nonneg _)
    all_goals simp only [map_add, map_smul, dil_level (del_level e) (scale_ne _), theta_homog e' _ (scale_ne _) _, r (del_mem e), r (theta_mem e'),
      Forms.add_apply, Forms.smul_apply, LinearMap.smul_apply]
    · simp [smul_comm z]
    · rw [del_eq, theta_eq, (h.confined M).dd h.nonneg (del_ideal e) x hx y l, (h.confined M).dd h.nonneg (theta_ideal e') x hx y l]; simp
  exact ⟨by simpa [d₁] using k false true 1, by simpa [d₂, sub_eq_add_neg] using k true false (-1)⟩

theorem yAt_le (x : Point n) : ‖yAt x‖ ≤ n * rho x := by
  rw [yAt_eq]; exact (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_len (βC · x) i) (le_len _ i)).trans (by simp [rho])

theorem cut_within (p : 0 ≤ T) (U : Forms n) : mul (cut T) U ∈ within n (T + 1) := fun x _ l => by
  have : Newton.rho x ≤ rho x := (pi_norm_le_iff_of_nonneg (rho_nonneg x)).2 fun a =>
    (norm_mul_le_of_le (le_len _ a.1) (le_len (βC · x) a.2)).trans_eq (mul_comm _ _)
  rw [mul_apply, cut_zero p (by nlinarith [norm_nonneg (yAt x)]), zero_smul]

theorem Tubular.size [NeZero n] {c V} (h : Tubular ht T c V) (m : IsModerate N ht) (p : ∀ M, 0 < c M) (z : d ≠ 0) (v : ∀ M, IsHorizontalForm d (V M)) (M₀) :
    ∃ C ≥ 0, ∀ M S x Q δ, Scene S x Q δ → size x ≤ M₀ → rho x ∈ Set.Ioc ((T + 1) * scale M) (2 * (T + 1) * scale M) →
      Size S d (V M x) (C * loss n d Q * (c M * ht x.1) * min 1 (2 * δ ^ 3 / scale M)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero z
  have T0 := h.nonneg
  obtain ⟨R, r⟩ : ∃ R, 2 * (T + 1) = R := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by linarith
  have t := m.tame (W := fun M => ((c M)⁻¹ : ℂ) • mul (cut R) (dil (scale M) (V M))) (fun _ => Submodule.smul_mem _ _ (cut_within (by linarith) _))
    ((((h.bdd.op (mul_mem_diffOps (cut R))).scale fun a => (c a.2)⁻¹).index Prod.swap 1 fun a => by
      rw [mul_left_comm, inv_mul_cancel₀ (p _).ne']; simp).congr fun a x _ => by
        simp only [map_smul, Forms.smul_apply, right_apply, mul_apply, ← Complex.coe_smul]; simp [cut_apply, rho])
  obtain ⟨C, C0, k⟩ := (enough_size n d 0).filter_mono (show pure (ops n : Set (FormOperator n)) ≤ _ by simp [enough])
    (wt := fun M g => c M * ht g) (G := fun M => mul (cut R) (dil (scale M) (V M))) (fun M g => mul_nonneg (p M).le (m.nonneg g))
    (fun B b M => (t B b M).imp fun C l i x hx s => by
      have := l i x hx s
      rwa [map_smul, Forms.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (p i).le,
        inv_mul_le_iff₀ (p i), mul_left_comm] at this) (M₀ + n * R)
  refine ⟨C * R ^ (8 * n + (d + 1)), by positivity, fun M S y Q δ s l a => ?_⟩
  have q := scale_pos M
  obtain ⟨x, rfl⟩ : ∃ x, zoom (scale M) x = y := ⟨zoom (scale M)⁻¹ y, by ext <;> simp⟩
  rw [r, rho_zoom q.le] at a
  have u : rho x ≤ R := by nlinarith [a.2]
  have Q1 := s.one
  refine (k M (Q := Q * R) x s.mem ?_ q (v M) (by simp [cut_one u]) (((h.confined M).drop (x := x) s.mem (by nlinarith [a.1])).imp_left fun z => ?_)
    (s.mono (by nlinarith)) ?_ s.dy).of_le ?_
  · have := (yAt_le x).trans (mul_le_mul_of_nonneg_left u n.cast_nonneg)
    simp only [Newton.size, zoom_p, detAt_zoom] at l ⊢; linarith [norm_nonneg (yAt (zoom (scale M) x))]
  · rw [value_eq] at z ⊢; simp [z]
  · have := s.α.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by linarith))
    rw [rho_zoom q.le, zoom_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg q.le, mul_left_comm] at this
    grw [le_of_mul_le_mul_left this q, u]
  have y : ‖yAt x‖ + δ ^ 3 / scale M ≤ 2 * δ ^ 3 / scale M := by
    rw [two_mul, add_div, add_le_add_iff_right, le_div_iff₀' q]; simpa [abs_of_pos q] using s.y
  have := (s.mono (T := Q * R) (by nlinarith)).loss_pos (d + 1); have := p M; have := m.nonneg x.1
  rw [pow_zero, div_one]; grw [y]
  exact le_of_eq (by simp only [loss, zoom_g]; ring)

theorem exists_annulus (p : 0 ≤ T) (z : 0 < rho x) (l : rho x ≤ 2 * (T + 1)) : ∃ M, rho x ∈ Set.Ioc ((T + 1) * scale M) (2 * (T + 1) * scale M) := by
  obtain ⟨M, a, b⟩ := exists_nat_pow_near_of_lt_one (y := (2⁻¹ : ℝ)) (div_pos z (by linarith)) (div_le_one_of_le₀ l (by linarith)) (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (by linarith), pow_succ] at a; rw [div_le_iff₀' (by linarith)] at b
  exact ⟨M, by unfold scale; linarith, b⟩

theorem rate_min (p : 0 < δ) (M) : rate M * min 1 (2 * δ ^ 3 / scale M) ≤ 2 * δ := by
  have q := scale_pos M
  have r : rate M ^ 3 ≤ scale M := by rw [rate, pow_right_comm]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) M
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  grw [mul_pow, r, pow_le_of_le_one (by positivity) (min_le_left ..) three_ne_zero, min_le_right, mul_div_cancel₀ _ q.ne']
  linarith [pow_pos p 3]

end FormsAsCovers.Infinity.Thom
