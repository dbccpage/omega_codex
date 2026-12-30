import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.DiagonalExistence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.BasePolarisation

namespace FormsAsCovers.Infinity.True

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Jet jet Bounds Atlas Same Fibre)
open Capelli (Mat Weights toForm HasCharacter NonResonant)
open Polar (pol convex_divisor_aux_of_bounded)
open scoped MatrixGroups

variable {P : Type} {Y : Tests.Space P} {n m κ : ℕ} {F : Fibre Y} {y₀ t R L : ℝ}

section

variable (A : Atlas n F) {x y : Point n} {Γ : Subgroup SL(n, ℂ)} {ht : Mat n → ℝ}

structure Fit (y₀ : ℝ) : Prop where
  crude : A.WeakAtlasBound y₀
  small {x : Point n} : x ∈ A.Ω → ‖yAt x‖ < y₀
  short : ∃ C : ℝ, ∀ x ∈ A.Ω, |Real.log ‖detAt x‖| ≤ 1 → ∀ t > (0 : ℝ), ‖yAt x‖ = t ^ 8 → ∀ e, Size (A.short x) 1 (by₁ (Thom.dyCovector e x) exteriorUnit) (C * t ^ 7)

structure Beside (t : ℝ) (x : Point n) : Prop where
  mem : x ∈ A.Ω
  det : |Real.log ‖detAt x‖| ≤ 1
  pos : 0 < t
  one : t ≤ 1
  eq : ‖yAt x‖ = t ^ 8

def Moderate (Γ : Subgroup SL(n, ℂ)) (R : ℝ) (x : Point n) : Prop :=
  ∃ γ ∈ Γ, ‖(Norm.translate γ.1 x).1‖ ≤ R ∧ ∀ a b, ‖(Matrix.of (Norm.translate γ.1 x).1)⁻¹ a b‖ ≤ R

variable {A}

theorem Moderate.mono (h : Moderate Γ R x) (l : R ≤ L) : Moderate Γ L x := h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun a b => (h.2.2 a b).trans l⟩

theorem rho_same (h : Same Γ x y) : Thom.rho y = Thom.rho x := by
  obtain ⟨γ, -, c, d, e, rfl⟩ := h
  rw [rho_rescale, e, one_mul, show Norm.translate γ.1 x = rightAt γ x from rfl]; simp [Thom.rho]

namespace Beside

variable (h : Beside A t x)
include h

theorem inDom : x ∈ dom n := ⟨(A.ne h.mem).1, (A.ne h.mem).2.2⟩

theorem det_le : ‖detAt x‖ ≤ 3 ∧ ‖detAt x‖⁻¹ ≤ 3 := by
  have le {u : ℝ} (l : u ≤ 1) : u.exp ≤ 3 := (Real.exp_le_exp.2 l).trans Real.exp_one_lt_three.le
  rw [← Real.exp_log (norm_pos_iff.2 h.inDom.2), ← Real.exp_neg]
  exact ⟨le (abs_le'.1 h.det).1, le (abs_le'.1 h.det).2⟩

theorem y_le : ‖yAt x‖ ≤ 1 := h.eq.trans_le (pow_le_one₀ h.pos.le h.one)

theorem size_le (p : ‖x.2.1‖ = 1) : size x ≤ 9 := by rw [size, p]; linarith [h.det_le.1, h.det_le.2, h.y_le]

theorem same (fit : Fit A y₀) (s : Same A.Γ x y) : Beside A t y := by
  have ne : yAt y ≠ 0 := norm_pos_iff.1 (s.base.2 ▸ h.eq ▸ pow_pos h.pos 8)
  exact ⟨fit.crude.mem (fun e => by simp [yAt, e] at ne) (fun e => by simp [yAt, e] at ne) (s.base.1 ▸ h.inDom.2) (s.base.2 ▸ fit.small h.mem),
    s.base.1 ▸ h.det, h.pos, h.one, s.base.2 ▸ h.eq⟩

end Beside

theorem exists_unit (hx : x ∈ dom n) {γ} (i : γ ∈ Γ) : ∃ y, Same Γ x y ∧ y.1 = (Norm.translate γ.1 x).1 ∧ ‖y.2.1‖ = 1 :=
  have q := norm_ne_zero_iff.2 hx.1
  ⟨_, ⟨γ, i, (‖x.2.1‖ : ℂ)⁻¹, ‖x.2.1‖, by simp [q], rfl⟩, rfl, by simp [rescale, Norm.translate, norm_smul, q]⟩

theorem bounds_of (hx : x ∈ dom n) (p : ‖x.2.1‖ = 1) (r : 1 ≤ R) (g : ‖x.1‖ ≤ R) (inv : ∀ a b, ‖(Matrix.of x.1)⁻¹ a b‖ ≤ R) (l : 1 ≤ L)
    (low : Real.exp (-L) ≤ Thom.rho x) : Bounds ((n ^ 2 + 3) * R * bulk x * L) x := by
  have b := one_le_bulk x; have : (0 : ℝ) ≤ n := n.cast_nonneg
  have three : 3 * R ≤ (n ^ 2 + 3) * R * bulk x * L := by grw [← b, ← l]; nlinarith
  refine ⟨by linarith, ?_, hx.2, fun i k => by linarith [inv i k], (inv_le_one_of_one_le₀ (by linarith)).trans p.ge, ?_⟩
  · have : Newton.len (βC · x) ≤ bulk x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [show bulk x = 1 + ∑ i, ‖βC i x‖ ^ 2 from rfl]⟩
    refine norm_prod_le_iff.2 ⟨by linarith, norm_prod_le_iff.2 ⟨by linarith, ?_⟩⟩
    grw [α_le hx g, this, ← l, ← show (n : ℝ) ≤ n ^ 2 + 3 by nlinarith]; linarith
  have β : ‖(βC · x)‖ ≤ n * (‖x.2.2‖ * R) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [βC_apply]; exact Norm.norm_dot (norm_le_pi_norm _) (inv · i)
  have : Thom.rho x ≤ Real.exp (n ^ 2 * R) * ‖x.2.2‖ := by
    have := Thom.len_nonneg x.2.1
    grw [Thom.rho, Thom.len_le, Thom.len_le, β, p, ← Real.add_one_le_exp, ← le_add_of_nonneg_right (a := (n : ℝ) ^ 2 * R) zero_le_one]
    exact le_of_eq (by linear_combination n * ‖x.2.2‖ * R * Real.mul_self_sqrt n.cast_nonneg)
  refine le_of_mul_le_mul_left ((low.trans this).trans' ?_) (Real.exp_pos _)
  rw [← Real.exp_add, Real.exp_le_exp]; grw [← b]
  nlinarith [le_mul_of_one_le_right (show 0 ≤ (n : ℝ) ^ 2 * R by positivity) l]

theorem exists_reduced (fit : Fit A y₀) (red : Reduces A.Γ ht κ) : ∃ C : ℝ, ∀ {x t L}, Beside A t x → 1 ≤ L → Real.exp (-L) ≤ Thom.rho x →
    ∃ y R, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ Bounds R y ∧ R ^ κ * (ht y.1 / bulk y ^ κ) ≤ C * L ^ κ := by
  obtain ⟨C, red⟩ := red 9
  refine ⟨C * (n ^ 2 + 3) ^ κ, fun {x t L} h l low => ?_⟩
  obtain ⟨v, s, e, p⟩ := exists_unit h.inDom (one_mem A.Γ)
  obtain ⟨γ, i, R, r, red⟩ := red v (h.same fit s).inDom ((h.same fit s).size_le p)
  obtain ⟨y, s, e', p⟩ := exists_unit h.inDom i
  rw [show (rightAt γ v).1 = y.1 by rw [e']; simp only [rightAt, e]; simp [Norm.translate]; rfl] at red
  have := one_le_bulk y
  exact ⟨y, _, s, p, bounds_of (h.same fit s).inDom p r red.1 red.2.1 l (rho_same s ▸ low), by grw [← red.2.2]; simp only [mul_pow]; exact le_of_eq (by field_simp)⟩

theorem size_half {S d w c} (h : Size (n := n) S d w c) : Size S d ((2⁻¹ : ℂ) ^ m • w) c :=
  (h.smul _).of_le (mul_le_of_le_one_left h.nonneg (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by norm_num)))

end

variable {A : Atlas (m + 2) F} {x : Point (m + 2)} {ht : Mat (m + 2) → ℝ} {f : Weights (m + 2)}

theorem Fit.exists_scene (fit : Fit A y₀) : ∃ e : ℕ, ∀ {x t R}, Beside A t x → Bounds R x → ‖x.2.1‖ = 1 → ∃ Q δ, Scene (A.short x) x Q δ ∧
    Thom.loss (m + 2) (2 * (m + 1)) Q ≤ R ^ e ∧ δ ≤ R ^ e * t ∧ (t ^ 6 ≤ Thom.rho x → δ ^ 3 / Thom.rho x ≤ R ^ e * t) ∧ (Thom.rho x ≤ 1 →
      Size (A.short x) (2 * (m + 1)) (polyForm x - Theta x) (R ^ e * Thom.rho x) ∧
      Size (A.short x) (2 * (m + 1)) (thomForm x) (R ^ e * (Thom.rho x + min 1 (δ ^ 3 / Thom.rho x)))) := by
  obtain ⟨k, frame⟩ := fit.crude.frame
  obtain ⟨a, scene⟩ := Thom.exists_scene (m + 2) k
  obtain ⟨C, short⟩ := fit.short
  obtain ⟨C₁, theta⟩ := Theta_size (n := m + 2) 9 1
  obtain ⟨C₂, near⟩ := polyForm_near (n := m + 2) 0 9 1
  have big (c : ℝ) := convex_divisor_aux_of_bounded (fun R => c * Thom.loss (m + 2) (2 * (m + 1)) (R ^ a)) (by unfold Thom.loss; bounded)
  obtain ⟨e, l₀, l₁, l₂, l₃⟩ := ((big 1).and ((big C₁).and ((big C₂).and (convex_divisor_aux_of_bounded fun _ => max 1 C)))).exists
  refine ⟨e, fun {x t R} h b p => ?_⟩
  have := h.pos; have := b.two
  obtain ⟨i, fr⟩ := frame R x h.mem b
  obtain ⟨δ, pδ, eδ⟩ : ∃ δ > 0, δ ^ 3 = max 1 C * t ^ 7 := ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) three_ne_zero⟩
  have s := (scene b fr pδ).1 (by grw [eδ, h.eq, ← le_max_left, one_mul]; exact pow_le_pow_of_le_one h.pos.le h.one (by simp))
    fun e => (short x h.mem h.det t h.pos h.eq e).of_le (by grw [eδ, ← le_max_right])
  have := s.pos
  refine ⟨_, δ, s, by simpa using l₀ R b.two, ?_, fun l => ?_, fun l => ?_⟩
  · grw [← l₃ R b.two]
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [eδ, mul_pow]
    exact mul_le_mul (le_self_pow₀ (le_max_left ..) (by simp)) (pow_le_pow_of_le_one h.pos.le h.one (by simp)) (by positivity) (by positivity)
  · grw [← l, eδ, l₃ R b.two]; exact le_of_eq (by field_simp)
  have near : Size (A.short x) (2 * (m + 1)) (polyForm x - Theta x) (R ^ e * Thom.rho x) :=
    (near _ x _ δ s (h.size_le p) l).of_le (mul_le_mul_of_nonneg_right (l₂ R b.two) s.pos.le)
  have := near.plus (((theta _ x _ δ s (h.size_le p) l).resolve_left (by omega)).of_le (mul_le_mul_of_nonneg_right (l₁ R b.two) (by positivity)))
  rw [sub_add_cancel, ← mul_add] at this
  exact ⟨near, size_half this⟩

theorem Fit.exists_thom (fit : Fit A y₀) : ∃ e : ℕ, ∀ {x t R}, Beside A t x → Bounds R x → ‖x.2.1‖ = 1 → Thom.rho x ≤ 1 →
    Size (A.short x) (2 * (m + 1)) (thomForm x) (2 * R ^ e) ∧ (t ^ 6 ≤ Thom.rho x → Size (A.short x) (2 * (m + 1)) (thomForm x) (R ^ e * (Thom.rho x + R ^ e * t))) :=
  fit.exists_scene.imp fun e scene x t R h b p l => by
    obtain ⟨_, _, -, -, -, edge, form⟩ := scene h b p
    have := b.two
    exact ⟨(form l).2.of_le (by grw [min_le_left, l]; linarith), fun k => (form l).2.of_le (by grw [min_le_right, edge k])⟩

variable (A) in
structure Good (f : Mat (m + 2) → ℂ) (ω : Point (m + 2) → Jet (m + 2)) (X t : ℝ) (x : Point (m + 2)) : Prop where
  factor : ∃ a : Fin 3 → ExteriorFockSpace (Idx (m + 2)), (ω x).2 = (by₁ (Thom.dyCovector true x) (a 0), by₁ (Thom.dyCovector false x) (a 1), by₁ (Thom.dyCovector true x) (by₁ (Thom.dyCovector false x) (a 2))) ∧
    ∀ i, Size (A.short x) (2 * (m + 1)) (a i) X
  value : Size (A.short x) (2 * (m + 1)) (ω x).1 X
  edge : t ^ 6 ≤ Thom.rho x → Size (A.short x) (2 * (m + 1)) (ω x).1 (X * t)
  core : Thom.rho x ≤ t ^ 6 → Size (A.short x) (2 * (m + 1)) ((ω x).1 - f x.1 • thomForm x) (X * t) ∧
    ∃ S, Size (A.short x) (2 * (m + 1)) (thomForm x) S ∧ ‖f x.1‖ * S ^ 2 ≤ X

theorem Good.mono {f ω} (h : Good A f ω R t x) (p : 0 ≤ t) (l : R ≤ L) : Good A f ω L t x :=
  have k := mul_le_mul_of_nonneg_right l p
  ⟨h.1.imp fun _ => .imp_right fun h i => (h i).of_le l, h.2.of_le l, fun e => (h.3 e).of_le k, fun e => (h.4 e).imp (·.of_le k) (.imp fun _ => .imp_right l.trans')⟩

structure IsCore (ht : Mat (m + 2) → ℝ) (κ : ℕ) (f : Weights (m + 2)) (T : ℝ) (ω : Point (m + 2) → Jet (m + 2)) : Prop where
  factor (M) : ∃ C, ∀ S x Q δ, Scene S x Q δ → size x ≤ M → ∃ a : Fin 3 → ExteriorFockSpace (Idx (m + 2)),
    (ω x).2 = (by₁ (Thom.dyCovector true x) (a 0), by₁ (Thom.dyCovector false x) (a 1), by₁ (Thom.dyCovector true x) (by₁ (Thom.dyCovector false x) (a 2))) ∧
      ∀ i, Size S (2 * (m + 2 - 1)) (a i) (C * (Thom.loss (m + 2) (2 * (m + 2 - 1)) Q * (ht x.1 / bulk x ^ κ)))
  faint : Faint ht κ (2 * (m + 1)) 1 fun (_ : Unit) x => (ω x).1 - (cut T x * f x.1) • Theta x

set_option maxHeartbeats 600000 in
theorem Fit.exists_good (fit : Fit A y₀) : ∃ e : ℕ, ∀ {ht κ f T ω}, 1 ≤ T → IsCore ht κ f T ω → (∀ g, 0 < ht g) → BoundedBy ht f → ∃ C ≥ 0, ∀ {x t R},
    Beside A t x → Bounds R x → ‖x.2.1‖ = 1 → Good A f ((2⁻¹ : ℂ) ^ (m + 1) • ω) (C * (R ^ e * (ht x.1 / bulk x ^ κ))) t x := by
  obtain ⟨e, scene⟩ := fit.exists_scene
  refine ⟨e * 2, fun {ht κ f T ω} one d pos bdd => ?_⟩
  obtain ⟨C₁, factor⟩ := d.factor 9
  obtain ⟨C₂, faint⟩ := d.faint 9
  obtain ⟨C₄, theta⟩ := Theta_size (n := m + 2) 9 (T + 1)
  obtain ⟨C₃, p₃, weight⟩ : ∃ C ≥ 0, ∀ x ∈ dom (m + 2), size x ≤ 9 → Thom.rho x ≤ T + 1 → ‖f x.1‖ ≤ C * (ht x.1 / bulk x ^ κ) := by
    obtain ⟨C, le⟩ := bdd []
    refine ⟨|C| * (1 + ((T + 1) * 9) ^ 2) ^ κ, by positivity, fun x hx s l => (le x.1 hx.2).trans ?_⟩
    have := one_le_bulk x; have := pos x.1
    grw [← pow_le_pow_left₀ (by positivity) (bulk_le hx s l) κ, ← le_abs_self C]; exact le_of_eq (by field_simp)
  refine ⟨|C₁| + |C₂| + C₃ * |C₄| + 4 * C₃, by positivity, fun {x t R} h b p => ?_⟩
  obtain ⟨Q, δ, s, loss, lδ, edge, form⟩ := scene h b p
  obtain ⟨a, ea, factor⟩ := factor _ x Q δ s (h.size_le p)
  replace faint : Size (A.short x) (2 * (m + 1)) ((ω x).1 - (cut T x * f x.1) • Theta x) (C₂ * (Thom.loss (m + 2) (2 * (m + 1)) Q * (1 * ht x.1 / bulk x ^ κ) * δ)) :=
    faint () _ x Q δ s (h.size_le p)
  replace weight := weight x h.inDom (h.size_le p)
  have ph : 0 < ht x.1 / bulk x ^ κ := by have := one_le_bulk x; have := pos x.1; positivity
  have pB : 1 ≤ R ^ e := one_le_pow₀ (one_le_two.trans b.two)
  rw [one_mul] at faint; rw [pow_mul]
  generalize ht x.1 / bulk x ^ κ = u at faint weight factor ph ⊢
  generalize R ^ e = B at *
  have := h.pos; have := s.pos; have := s.small; have := s.loss_pos (2 * (m + 1)); have sq : B ≤ B ^ 2 := by nlinarith
  have q₁ : 0 ≤ |C₁| * (B ^ 2 * u) := by positivity
  have q₂ : 0 ≤ |C₂| * (B ^ 2 * u) := by positivity
  have q₃ : 0 ≤ C₃ * (B ^ 2 * u) := by positivity
  have q₄ : 0 ≤ C₃ * |C₄| * (B ^ 2 * u) := by positivity
  replace faint := faint.of_le (d := |C₂| * (B ^ 2 * u) * t) (by nth_grw 1 [le_abs_self C₂]; grw [loss, lδ]; linarith)
  have tube {r} (l : min 1 (δ ^ 3 / Thom.rho x) ≤ B * r) : Size (A.short x) (2 * (m + 1)) ((cut T x * f x.1) • Theta x) (C₃ * |C₄| * (B ^ 2 * u) * r) := by
    have : 0 ≤ r := nonneg_of_mul_nonneg_right (l.trans' (by positivity)) (by positivity)
    obtain k | k := le_or_gt (Thom.rho x) (T + 1)
    swap
    · rw [cut_zero (by linarith) k, zero_mul, zero_smul]; exact Size.zero.of_le (by positivity)
    refine (Size.smul (((theta _ x Q δ s (h.size_le p) k).resolve_left (by omega)).of_le (d := |C₄| * B * (B * r)) ?_) _).of_le ?_
    · grw [← l, ← loss, ← le_abs_self]; rfl
    · grw [norm_mul, weight k, cut_apply, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.smoothTransition.le_one]; linarith
  refine ⟨⟨fun i => (2⁻¹ : ℂ) ^ (m + 1) • a i, by simp only [Pi.smul_apply, Prod.smul_snd, ea, Prod.smul_mk, map_smul], fun i => size_half ((factor i).of_le ?_)⟩,
    size_half (sub_add_cancel (ω x).1 _ ▸ faint.add (tube (r := 1) (by simp [pB])) (by grw [h.one]; linarith)),
    fun l => size_half (sub_add_cancel (ω x).1 _ ▸ faint.add (tube ((min_le_right ..).trans (edge l))) (by rw [← add_mul]; gcongr ?_ * _; linarith)), fun l => ?_⟩
  · refine le_trans (b := |C₁| * (B ^ 2 * u)) (by grw [← sq, ← loss, ← le_abs_self]; rfl) (by linarith)
  replace l := l.trans (pow_le_of_le_one h.pos.le h.one (by simp))
  have k := l.trans h.one
  replace weight := weight (by linarith)
  refine ⟨?_, 2 * B, (form k).2.of_le (by grw [min_le_left, k]; linarith), by grw [weight]; linarith⟩
  convert size_half (m := m + 1) ((faint.sub (((form k).1.smul (f x.1)).of_le (d := C₃ * (B ^ 2 * u) * t) (by grw [weight, l, ← sq]; linarith))).of_le
    (d := (|C₁| + |C₂| + C₃ * |C₄| + 4 * C₃) * (B ^ 2 * u) * t) (by rw [← add_mul]; gcongr ?_ * _; linarith)) using 1
  simp only [cut_one (k.trans one), thomForm, Pi.smul_apply, Prod.smul_fst, Nat.add_one_sub_one]; module

theorem Fit.limit_tube (fit : Fit A y₀) (py : 0 < y₀) : ∀ᶠ a in atTop, ∀ {ht N f Z T L}, IsModerate N ht → BoundedBy ht f → Reduces A.Γ ht a → (∀ γ ∈ A.Γ, Fixes γ f) →
    0 ≤ T → 1 ≤ L → (∀ x ∈ A.points Z, (∃ t, Beside A t x) ∧ ‖yAt x‖ ≤ y₀ / 2 ∧ Real.exp (-L) ≤ Thom.rho x) → A.Limit Z (m + 1) (tubeJet T f) := by
  obtain ⟨k, frame⟩ := fit.crude.frame
  obtain ⟨q, scene⟩ := Thom.exists_scene (m + 2) k
  obtain ⟨c, limit⟩ := fit.crude.limit'
  obtain ⟨e, loss⟩ := pol (fun R => Thom.loss (m + 2) (2 * (m + 1) + 2) (R ^ q)) (by unfold Thom.loss; bounded)
  filter_upwards [eventually_ge_atTop (e + c)] with a big ht N f Z T L mod b red fix pT l inside
  obtain ⟨M, lt⟩ : ∃ M, scale M < Real.exp (-L) := exists_pow_lt_of_lt_one (Real.exp_pos _) (by norm_num)
  have moved : ∀ γ : SL(m + 2, ℂ), ∃ g : Weights (m + 2), right γ (toForm f) = toForm g ∧ ∀ x ∈ invertibles _, g x = f (Newton.times x fun i j => γ i j) := fun γ => by
    have d (g : Mat _) : (Matrix.of (Newton.times g fun i j => γ i j)).det = (Matrix.of g).det := detAt_right γ (g, 0)
    have s (g : Mat _) (h : (Matrix.of g).det ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun g => f (Newton.times g fun i j => γ i j)) g :=
      ContDiffAt.comp (g := f) g (f.smooth (d g ▸ h)) (by unfold Newton.times; fun_prop)
    exact ⟨.of _ s, right_toForm γ fun x hx => Weights.of_apply hx.2, fun _ => Weights.of_apply⟩
  choose g r eq using moved
  have good := good_mul (cut_good (n := m + 2) (T := T)) (thomAt_good M) (zero_add _)
  have comm (γ U) : right γ (mul (cut T) (thomAt M U)) = mul (cut T) (thomAt M (right γ U)) := LinearMap.congr_fun (sym_right good.1 γ) U
  have leaf : mul (cut T) (thomAt M (toForm f)) ∈ Capelli.leafForms _ (2 * (m + 1)) := good_leaf good f
  have tame := mod.tame (ι := Unit) (fun _ => cut_within pT (thomAt M (toForm f)))
    ((((((bdd_toForm ((b.bdd mod).congr eq)).op (thom_mem IsForm.diffOps)).dil (scale M)⁻¹).op (mul_mem_diffOps (cut T))).reindex Prod.snd).congr fun a x _ => by
      simp only [comm, r]; rfl)
  have same (x) (i : x ∈ A.points Z) : tubeJet T f x = jet (mul (cut T) (thomAt M (toForm f))) x :=
    Norm.jet_congr <| eventually_of_mem ((isOpen_far _).mem_nhds ⟨(inside x i).1.choose_spec.inDom, lt.trans_le (inside x i).2.2⟩) fun y h => by
      simp [Theta_eq h.1 h.2, thomAt_toForm, mul_smul]
  have fixed (γ) (i : γ ∈ A.Γ) : Norm.FixedBy γ.1 (mul (cut T) (thomAt M (toForm f))) := fixedBy_of fun x => by
    rw [← right_apply, comm, right_toForm γ fun x _ => (fix γ i x.1).symm]
  generalize mul (cut T) (thomAt M (toForm f)) = w at *
  obtain ⟨C, pC, coeffs⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => (enough_coeffs (isDifferentialOfDegree_partOp j).mem a).filter_mono
    (show pure (ops (m + 2) : Set (FormOperator _)) ≤ _ by simp [enough]) (wt := fun _ : Unit => ht) (U := fun _ => w) (fun _ => mod.nonneg) tame 9)).exists
  obtain ⟨E, red⟩ := exists_reduced fit red
  suffices A.Limit Z (m + 1) (jet w) from fun ε p => (this ε p).imp fun _ => .imp_right fun h x i => same x i ▸ h x i
  refine limit (δ := 3⁻¹) (by simp) (half_pos py).le (half_lt_self py) (fun x i => let ⟨_, h⟩ := (inside x i).1
    ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 h.inDom.2) h.det_le.2, (inside x i).2.1⟩) (fun x i => w.smooth x ⟨(A.ne i).1, (A.ne i).2.2⟩) leaf.1 leaf.2 fixed
    ⟨C * (E * L ^ a), fun x i => ?_⟩
  obtain ⟨⟨t, h⟩, -, low⟩ := inside x i
  obtain ⟨y, R, s, p, B, le⟩ := red h l low
  replace h := h.same fit s
  obtain ⟨_, fr⟩ := frame R y h.mem B
  have two := B.two; have := mod.nonneg y.1; have := one_le_bulk y
  have sc := (scene B fr (two_pos.trans_le two)).2 ((norm_snd_le y.2).trans ((norm_snd_le y).trans (B.norm.trans (le_self_pow₀ (by linarith) three_ne_zero))))
  have all (j) : Size (A.short y) (2 * (m + 1) + partDeg j) (part j (jet w y)) (C * (E * L ^ a) / R ^ c) := by
    rw [part_jet h.inDom .rfl]
    refine (((isDifferentialOfDegree_partOp j).hor leaf).size h.inDom sc.toFits (t := 1) (c := C * ht y.1 / bulk y ^ a) zero_le_one (by grw [sc.α, min_le_left])
      (by convert (coeffs j () y h.inDom (h.size_le p)).1; ext; simp [stretch]) (e := 2 * (m + 1) + 2) (by fin_cases j <;> simp [partDeg])).of_le ?_
    grw [loss R two, ← le, ← pow_le_pow_right₀ (one_le_two.trans two) big, pow_add]; exact le_of_eq (by field_simp)
  exact ⟨y, R, s, B, all 0, all 1, all 2, all 3⟩

variable (A y₀) in
structure IsShape (f : Mat (m + 2) → ℂ) (ω : Point (m + 2) → Jet (m + 2)) (b : ℕ) : Prop where
  limit {Z : P → ℝ} {L : ℝ} : 1 ≤ L → (∀ x ∈ A.points Z, (∃ t, Beside A t x) ∧ ‖yAt x‖ ≤ y₀ / 2 ∧ Real.exp (-L) ≤ Thom.rho x) → A.Limit Z (m + 1) ω
  good {x : Point (m + 2)} {t L : ℝ} : Beside A t x → 2 ≤ L → Real.exp (-L) ≤ Thom.rho x →
    ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ Good A f ω (L ^ b) t y ∧ (Thom.rho x ≤ 1 → Moderate A.Γ L x → Bounds (L ^ b) y)

theorem Moderate.exists_label (k : Moderate A.Γ L x) (fit : Fit A y₀) (h : Beside A t x) (l : 1 ≤ L) (low : Real.exp (-L) ≤ Thom.rho x) (up : Thom.rho x ≤ 1) :
    ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ Bounds (((m + 2 : ℕ) ^ 2 + 3) * L * (1 + (1 * 9) ^ 2) * L) y := by
  obtain ⟨γ, i, k⟩ := k
  obtain ⟨y, s, e, p⟩ := exists_unit h.inDom i
  rw [← e] at k; rw [← rho_same s] at low up
  replace h := h.same fit s
  exact ⟨y, s, p, (bounds_of h.inDom p l k.1 k.2 l low).mono (by grw [bulk_le h.inDom (h.size_le p) up])⟩

theorem Fit.eventually_good (fit : Fit A y₀) : ∀ᶠ a in atTop, ∀ {ht N f T ω}, IsModerate N ht → (∀ g, 0 < ht g) → BoundedBy ht f → Reduces A.Γ ht a → 1 ≤ T →
    IsCore ht a f T ω → ∃ b : ℕ, ∀ {x t L}, Beside A t x → 2 ≤ L → Real.exp (-L) ≤ Thom.rho x →
      ∃ y, Same A.Γ x y ∧ ‖y.2.1‖ = 1 ∧ Good A f ((2⁻¹ : ℂ) ^ (m + 1) • ω) (L ^ b) t y ∧ (Thom.rho x ≤ 1 → Moderate A.Γ L x → Bounds (L ^ b) y) := by
  obtain ⟨e, good⟩ := fit.exists_good
  filter_upwards [eventually_ge_atTop e] with a big ht N f T ω mod pos bdd red one d
  obtain ⟨C, pC, good⟩ := good one d pos bdd
  obtain ⟨E, label⟩ := exists_reduced fit red
  obtain ⟨M, grow⟩ := mod.le
  obtain ⟨c, size⟩ := pol fun L => ((m + 2 : ℕ) ^ 2 + 3) * L * (1 + (1 * 9) ^ 2) * L
  let o : Mat (m + 2) := fun i j => if i = j then 1 else 0
  obtain ⟨b, l₁, l₂, l₃⟩ := ((convex_divisor_aux_of_bounded fun L => C * (E * L ^ a)).and ((convex_divisor_aux_of_bounded fun L => C * ((L ^ c) ^ e * (|M| * (1 + L ^ c + 3) ^ N * ht o))).and (convex_divisor_aux_of_bounded (· ^ c)))).exists
  refine ⟨b, fun {x t L} h l low => ?_⟩
  by_cases k : Thom.rho x ≤ 1 ∧ Moderate A.Γ L x
  · obtain ⟨y, s, p, B⟩ := k.2.exists_label fit h (by linarith) low k.1
    replace B := B.mono (size L l); replace h := h.same fit s
    refine ⟨y, s, p, (good h B p).mono h.pos.le ((l₂ L l).trans' ?_), fun _ _ => B.mono (l₃ L l)⟩
    have := grow y.1 h.inDom.2 o (show Matrix.det 1 ≠ 0 by simp)
    rw [show Newton.times y.1 o = y.1 by ext; simp [Newton.times, o]] at this
    have po := pos o
    grw [div_le_self (pos _).le (one_le_pow₀ (one_le_bulk y)), this]
    gcongr; exacts [le_abs_self _, (norm_fst_le y).trans B.norm, h.det_le.2]
  obtain ⟨y, R, s, p, B, le⟩ := label h (by linarith) low
  have := pos y.1; have := one_le_bulk y
  exact ⟨y, s, p, (good (h.same fit s) B p).mono h.pos.le (by grw [← l₁ L l, ← le, pow_le_pow_right₀ (one_le_two.trans B.two) big]), fun a b => (k ⟨a, b⟩).elim⟩

theorem Fit.eventually_shape (fit : Fit A y₀) (py : 0 < y₀) : ∀ᶠ a in atTop, ∀ {ht N f T ω}, IsModerate N ht → (∀ g, 0 < ht g) → BoundedBy ht f → Reduces A.Γ ht a →
    (∀ γ ∈ A.Γ, Fixes γ f) → 1 ≤ T → IsDiagonal ht a f T ω → ∃ b, IsShape y₀ A f ((2⁻¹ : ℂ) ^ (m + 1) • ω) b := by
  filter_upwards [fit.eventually_good, diagonal_limit fit.crude, fit.limit_tube py] with a good rest tube ht N f T ω mod pos bdd red fix one d
  refine (good mod pos bdd red one ⟨d.factor, d.faint 0⟩).imp fun b good => ⟨fun {Z L} l inside => ?_, good⟩
  have := (rest (Z := Z) mod.nonneg red ⟨9, _, (half_pos py).le, half_lt_self py, fun x i => let ⟨_, h⟩ := (inside x i).1
    ⟨(inside x i).2.1, by linarith [h.det_le.1, h.det_le.2, h.y_le]⟩⟩ fix d).linear (tube (T := T) mod bdd red fix (by linarith) l inside) 1
  rw [one_smul, sub_add_cancel] at this
  simpa only [sub_smul, one_smul, sub_add_cancel] using! this.linear this (2⁻¹ ^ (m + 1) - 1)

theorem Fit.exists_shape (fit : Fit A y₀) (py : 0 < y₀) {μ} (char : HasCharacter μ f) (free : ∀ e k, NonResonant (μ e) k) (fix : ∀ γ ∈ A.Γ, Fixes γ f)
    (decays : ∀ a, ∃ d ht, IsModerate d ht ∧ (∀ g, 0 < ht g) ∧ BoundedBy ht f ∧ Reduces A.Γ ht a) : ∃ ω b, IsShape y₀ A f ω b := by
  obtain ⟨a, shape⟩ := (fit.eventually_shape py).exists
  obtain ⟨N, ht, mod, pos, bdd, red⟩ := decays a
  obtain ⟨k, diag⟩ := exists_diagonal (n := m + 2) (by omega) N a
  obtain ⟨T, one, ω, d⟩ := diag mod pos char bdd (free · k)
  exact ⟨_, shape mod pos bdd red fix one d⟩

end FormsAsCovers.Infinity.True
