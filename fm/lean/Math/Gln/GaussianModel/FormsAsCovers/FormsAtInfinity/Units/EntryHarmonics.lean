import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SecondJets
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.CellError

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology MeasureTheory Real
open scoped ContDiff

variable {n K : ℕ} {p ξ : Vec n} {φ : ℂ → ℝ}

def RegularLine : ℕ → (ℂ → ℝ) → Prop
  | 0, φ => Bump φ
  | K + 1, φ => ∃ ψ, RegularLine K ψ ∧ φ = fun w => 2 * ψ w - ψ (w + 1) - ψ (w + -1)

theorem RegularLine.bump (h : RegularLine K φ) : Bump φ := by
  induction K generalizing φ with
  | zero => exact h
  | succ K ih => obtain ⟨ψ, h, rfl⟩ := h; exact (((ih h).const_mul 2).sub ((ih h).shift _)).sub ((ih h).shift _)

theorem Regular.line {Φ} (h : Regular p K Φ) (ne : p ≠ 0) : RegularLine K fun w => Φ (w • p) := by
  induction K generalizing Φ with
  | zero => exact ⟨h.1.comp (by fun_prop), h.2.comp_isClosedEmbedding (isClosedEmbedding_smul_left ne)⟩
  | succ K ih => obtain ⟨ψ, h, rfl⟩ := h; exact ⟨_, ih h, by simp [nabla, add_smul]⟩

theorem RegularLine.extend (h : RegularLine K φ) (e : ξ ⬝ᵥ p = 1) (v : Vec n) : ∃ Φ, Regular p K Φ ∧
    ∀ᶠ z : Vec n × Vec n in 𝓝 (v, p), ξ ⬝ᵥ z.2 ≠ 0 ∧ ∀ ζ : ℂ, Φ (z.1 + ζ • z.2) = φ (ξ ⬝ᵥ z.1 + ζ * ξ ⬝ᵥ z.2) := by
  have sm : ContDiff ℝ ∞ fun v : Vec n => ξ ⬝ᵥ v := by unfold dotProduct; fun_prop
  obtain ⟨R, -, hR⟩ := h.bump.exists_radius
  let b (z : Vec n × Vec n) := ‖z.1‖ + (R + ‖ξ ⬝ᵥ z.1‖) / ‖ξ ⬝ᵥ z.2‖ * ‖z.2‖ + R * ‖p‖
  have cb : ContinuousAt b (v, p) := by have := sm.continuous; simp only [b]; fun_prop (disch := simp [e])
  let B : ContDiffBump (0 : Vec n) := ⟨|b (v, p)| + 1, |b (v, p)| + 2, by positivity, by linarith⟩
  refine ⟨fun v => φ (ξ ⬝ᵥ v) * B (v - (ξ ⬝ᵥ v) • p), ?_, ?_⟩
  · clear_value B; clear hR
    induction K generalizing φ with
    | zero =>
      obtain ⟨S, -, hS⟩ := Bump.exists_radius h
      refine ⟨(h.1.comp sm).mul (B.contDiff.comp (contDiff_id.sub (sm.smul contDiff_const))), .intro (isCompact_closedBall (0 : Vec n) (B.rOut + S * ‖p‖)) fun v o => ?_⟩
      contrapose! o
      have := mem_ball_zero_iff.1 (B.support_eq ▸ Function.mem_support.2 (right_ne_zero_of_mul o))
      rw [mem_closedBall_zero_iff]; grw [← hS _ (left_ne_zero_of_mul o), ← this.le, ← norm_smul]; exact norm_le_norm_sub_add _ _
    | succ K ih => obtain ⟨ψ, h, rfl⟩ := h; exact ⟨_, ih h, by ext v; simp [nabla, e, add_smul]; ring⟩
  filter_upwards [cb.eventually_le_const (u := B.rIn) ((le_abs_self _).trans_lt (lt_add_one _)), ((sm.continuous.comp continuous_snd).continuousAt (x := (v, p))).eventually_ne (y := 0) (by simp [e])] with z l ne
  replace ne : ξ ⬝ᵥ z.2 ≠ 0 := ne
  refine ⟨ne, fun ζ => ?_⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  by_cases o : φ (ξ ⬝ᵥ z.1 + ζ * ξ ⬝ᵥ z.2) = 0
  · rw [o, zero_mul]
  rw [B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_trans ?_ l)), mul_one]
  grw [norm_sub_le, norm_add_le, norm_smul, norm_smul, hR _ o]; simp only [b]; gcongr
  rw [le_div_iff₀ (norm_pos_iff.2 ne), ← norm_mul]; linarith [hR _ o, norm_le_add_norm_add' (ξ ⬝ᵥ z.1) (ζ * ξ ⬝ᵥ z.2)]

theorem newton_line (h : Bump φ) (X : ℂ) {b : ℂ} {a : ℝ} (hb : b ≠ 0) (ha : a ≠ 0) :
    ∫ τ, weight a τ * ∫ ζ, gauss ζ * φ (X + ζ * exp τ * b) = (2 * π)⁻¹ * ∫ w, φ w • (‖w - X‖ ^ 2 + (‖b‖ * a) ^ 2)⁻¹ := by
  have b0 := norm_pos_iff.2 hb
  have one {c : ℝ} (z : 0 < c) : ∫ τ, exp (-2 * τ) * exp (-c * exp (-2 * τ)) = (2 * c)⁻¹ := by
    have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn fun s => exp (-c * s)
    simp only [image_univ, range_exp, Measure.restrict_univ, abs_exp, smul_eq_mul] at this
    rw [Measure.integral_comp_mul_left fun τ => exp τ * exp (-c * exp τ), ← this, integral_exp_mul_Ioi (by linarith)]; simp; ring
  let c (w : ℂ) := π * (‖w - X‖ ^ 2 + (‖b‖ * a) ^ 2) / ‖b‖ ^ 2
  have c0 (w) : 0 < c w := by positivity
  have e (τ) : weight a τ * ∫ ζ, gauss ζ * φ (X + ζ * exp τ * b) = ∫ w, φ w / ‖b‖ ^ 2 * (exp (-2 * τ) * exp (-c w * exp (-2 * τ))) := by
    have := blur_smul (n := 1) (fun v => φ (v 0)) (fun _ => X) 1 (exp τ * b)
    simp only [blur_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← mul_assoc, mul_smul_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_exp] at this
    have sc := Measure.integral_comp_smul_of_nonneg volume (fun w : ℂ => φ (X + w) / ‖b‖ ^ 2 * (exp (-2 * τ) * exp (-c (X + w) * exp (-2 * τ)))) (exp τ * ‖b‖) (hR := by positivity)
    rw [eq_inv_smul_iff₀ (by positivity), Complex.finrank_real_complex] at sc
    conv_rhs => rw [← integral_add_left_eq_self _ X, ← sc, ← integral_smul]
    rw [this, ← integral_const_mul]; congr 1; ext ζ
    have e2 : exp (-2 * τ) = (exp τ ^ 2)⁻¹ := by simp [← exp_nat_mul, exp_neg]
    have : exp (-c (X + (exp τ * ‖b‖) • ζ) * exp (-2 * τ)) = weight a τ * gauss ζ := by
      rw [weight, gauss, ← exp_add, e2]; congr 1; simp only [c, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs, abs_exp, abs_norm]; field_simp; ring
    rw [this, e2, smul_eq_mul]; field_simp
  simp only [e]
  rw [integral_integral_swap, ← integral_const_mul]
  · congr 1; ext w; rw [integral_const_mul, one (c0 w), smul_eq_mul]; simp only [c]; field_simp
  have := h.continuous
  refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by simp only [c, Function.uncurry_def]; fun_prop))).2
    ⟨.of_forall fun w => (Integrable.of_integral_ne_zero (by rw [one (c0 w)]; have := c0 w; positivity)).const_mul (φ w / ‖b‖ ^ 2), ?_⟩
  simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_of_nonneg (exp_pos _).le, integral_const_mul, one (c0 _)]
  exact Continuous.integrable_of_hasCompactSupport (.mul (by fun_prop) (.inv₀ (by simp only [c]; fun_prop) fun w => (mul_pos two_pos (c0 w)).ne'))
    (h.2.mono fun w => mt fun e => by simp [e])

theorem eq_zero_of_regular {k : ℂ → ℝ} (c : Continuous k) (t : ∀ w, Tendsto (fun j : ℕ => k (w + j)) atTop (𝓝 0)) (h : ∀ φ, RegularLine K φ → ∫ w, φ w * k w = 0) (w) : k w = 0 := by
  have step {u : ℂ → ℝ} (t : ∀ w, Tendsto (fun j : ℕ => u (w + j)) atTop (𝓝 0)) (e : u.Periodic 1) (w) : u w = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun j => by simpa using (e.nat_mul j w).symm) (t w)
  induction K generalizing k w with
  | zero => exact congrFun ((c.ae_eq_iff_eq volume continuous_const).1 (ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable fun φ a b => h φ ⟨a, b⟩)) w
  | succ K ih =>
    have t' (w a : ℂ) : Tendsto (fun j : ℕ => k (w + j + a)) atTop (𝓝 0) := by simpa only [add_right_comm w a] using t (w + a)
    have := ih (k := fun w => 2 * k w - k (w + -1) - k (w + 1)) (by fun_prop) (fun w => by simpa using (((t w).const_mul 2).sub (t' w (-1))).sub (t' w 1)) fun φ r => by
      have i (a b : ℂ) : Integrable fun w => φ (w + a) * k (w + b) := ((r.bump.shift a).continuous.mul (by fun_prop)).integrable_of_hasCompactSupport (r.bump.shift a).2.mul_right
      have e (a b a' b' : ℂ) := (integral_sub (((i 0 0).const_mul 2).sub' (i a b)) (i a' b')).trans (congrArg (· - _) (integral_sub ((i 0 0).const_mul 2) (i a b)))
      have s (a : ℂ) : ∫ w, φ (w + a) * k (w + 0) = ∫ w, φ (w + 0) * k (w + -a) := by rw [← integral_add_right_eq_self _ (-a)]; simp
      have := e 1 0 (-1) 0
      simp only [s 1, s (-1), ← e] at this
      convert this.symm.trans (Eq.trans ?_ (h _ ⟨φ, r, rfl⟩)) using 3
      · simp; ring
      · congr 1; ext; simp; ring
    exact step t (fun w => sub_eq_zero.1 (step (u := fun w => k (w + 1) - k w) (fun w => by simpa using (t' w 1).sub (t w))
      (fun w => by have := this (w + 1); simp only [add_neg_cancel_right] at this ⊢; linarith) w)) w

section Abstract

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def rePart (c : ℂ) (X : W →L[ℝ] ℂ) : W →L[ℝ] ℝ := Complex.reCLM.comp (c • X)

@[simp] theorem rePart_apply (c) (X : W →L[ℝ] ℂ) (v) : rePart c X v = (c * X v).re := rfl

theorem kernel_jet (Λ : Jets W →L[ℝ] ℝ) (X : W →L[ℝ] ℂ) {L : W → ℝ} {x : W} (s : ContDiffAt ℝ 2 L x) (k : ℂ → ℝ) (hk : ∀ w, k w = Λ (jet (fun y => (‖w - X y‖ ^ 2 + exp (2 * L y))⁻¹) x)) :
    (∀ w, Tendsto (fun j : ℕ => k (w + j)) atTop (𝓝 0)) ∧ ((∀ w, k w = 0) → ∀ c, Λ (jet L x) = 0 ∧ Λ (rePart c X, 0) = 0 ∧
      Λ (square (rePart c X + (jet L x).1) - (Complex.normSq c * exp (2 * L x) + 1) • square (jet L x).1) = 0) := by
  obtain ⟨s11, s22, s33, s12, s13, s23, S⟩ : ∃ s11 s22 s33 s12 s13 s23 : ℝ, ∀ (a b r : ℝ) (ℓ : W →L[ℝ] ℝ), (∀ v, ℓ v = a * (X v).re + b * (X v).im + r * (jet L x).1 v) →
      Λ (square ℓ) = a ^ 2 * s11 + b ^ 2 * s22 + r ^ 2 * s33 + (a * b) * s12 + (a * r) * s13 + (b * r) * s23 := by
    let B (u v : W →L[ℝ] ℝ) := Λ (square (u + v) - square u - square v)
    refine ⟨Λ (square (rePart 1 X)), Λ (square (rePart (-.I) X)), Λ (square (jet L x).1), B (rePart 1 X) (rePart (-.I) X), B (rePart 1 X) (jet L x).1, B (rePart (-.I) X) (jet L x).1, fun a b r ℓ e => ?_⟩
    simp only [B, show ∀ c z, c * Λ z = Λ (c • z) from fun c z => (Λ.map_smul c z).symm, ← map_add]; congr 1; ext <;> simp [square, e]; ring
  have q0 := exp_pos (2 * L x)
  have j3 := jet_comp s (u := fun s => exp (2 * s)) (.of_forall fun _ => (hasDerivAt_const_mul 2).exp) ((hasDerivAt_const_mul 2).exp.mul_const 2)
  have j1 (c : ℂ) (w : ℝ) := jet_comp (f := fun y => rePart c X y - w) (x := x) (by fun_prop) (u := (· ^ 2)) (u' := (2 * ·)) (.of_forall fun s => by simpa using hasDerivAt_pow 2 s) (hasDerivAt_const_mul 2)
  simp only [jet_linear] at j1
  generalize hq : exp (2 * L x) = q at q0 j3
  generalize h1 : Λ (rePart 1 X, 0) = l1; generalize h2 : Λ (rePart (-.I) X, 0) = l2; generalize h3 : Λ (jet L x) = l3
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * s11 + 2 * s22 + 2 * q * l3 + 4 * q * s33 := ⟨_, rfl⟩
  have form (a b : ℝ) : k (X x + ⟨a, b⟩) = (8 * (a ^ 2 * s11 + b ^ 2 * s22 + q ^ 2 * s33 + a * b * s12 - a * q * s13 - b * q * s23) -
      (a ^ 2 + b ^ 2 + q) * (J - 2 * a * l1 - 2 * b * l2)) / (a ^ 2 + b ^ 2 + q) ^ 3 := by
    have e (y) : ‖X x + ⟨a, b⟩ - X y‖ ^ 2 = (rePart 1 X y - ((X x).re + a)) ^ 2 + (rePart (-.I) X y - ((X x).im + b)) ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [hk, e]
    rw [jet_comp (f := fun y => (rePart 1 X y - ((X x).re + a)) ^ 2 + (rePart (-.I) X y - ((X x).im + b)) ^ 2 + exp (2 * L y)) (by fun_prop) (u := (·⁻¹))
      ((eventually_ne_nhds (by positivity)).mono fun _ => hasDerivAt_inv) ((hasDerivAt_pow 2 _).inv (by positivity)).neg,
      jet_add (by fun_prop) (by fun_prop), jet_add (by fun_prop) (by fun_prop), j1, j1, j3]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [S 1 0 0 (rePart 1 X) (by simp), S 0 1 0 (rePart (-.I) X) (by simp), S 0 0 1 (jet L x).1 (by simp), S (-2 * a) (-2 * b) (2 * q) _ (by simp [square, mul_comm q]), h1, h2, h3, hq, hJ]
    simp; field_simp; ring
  constructor
  · intro w
    obtain ⟨⟨a, b⟩, rfl⟩ : ∃ u, w = X x + u := ⟨w - X x, by simp⟩
    have t0 : Tendsto (fun a : ℝ => (a ^ 2 + b ^ 2 + q)⁻¹) atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))).inv_tendsto_atTop
    have t1 : Tendsto (fun a : ℝ => a / (a ^ 2 + b ^ 2 + q)) atTop (𝓝 0) := squeeze_zero' ((eventually_gt_atTop 0).mono fun a z => by positivity)
      ((eventually_gt_atTop 0).mono fun a z => by rw [← one_div, div_le_div_iff₀ (by positivity) z]; nlinarith) tendsto_inv_atTop_zero
    have := (((show Continuous fun z : ℝ × ℝ => z.1 * (8 * (z.2 ^ 2 * s11 + z.1 ^ 2 * (b ^ 2 * s22 + q ^ 2 * s33 - b * q * s23) + z.1 * z.2 * (b * s12 - q * s13)) - z.1 * (J - 2 * b * l2) + 2 * z.2 * l1)
      by fun_prop).tendsto' (0, 0) 0 (zero_mul _)).comp (t0.prodMk_nhds t1)).comp (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
    refine this.congr fun j => ?_
    rw [show X x + ⟨a, b⟩ + j = X x + ⟨a + j, b⟩ by simp [Complex.ext_iff, add_assoc], form]; simp only [Function.comp]
    generalize a + j = a; field_simp; ring
  intro zero c
  have E (a b : ℝ) := (div_eq_zero_iff.1 ((form a b).symm.trans (zero _))).resolve_right (by positivity)
  have cancel {u v : ℝ} : q * u = q * v → u = v := mul_left_cancel₀ q0.ne'
  obtain rfl : l1 = 0 := by linarith only [E 2 0, E (-2) 0, E 1 0, E (-1) 0]
  obtain rfl : l2 = 0 := by linarith only [E 0 2, E 0 (-2), E 0 1, E 0 (-1)]
  obtain rfl : s13 = 0 := cancel (by linarith only [E 1 0, E (-1) 0])
  obtain rfl : s23 = 0 := cancel (by linarith only [E 0 1, E 0 (-1)])
  obtain rfl : s12 = 0 := by linarith only [E 1 1, E 1 (-1)]
  have e0 : J = 8 * q * s33 := cancel (by linarith only [E 0 0])
  obtain rfl : s11 = q * s33 := by linarith only [E 1 0, E 0 0, e0]
  obtain rfl : s22 = q * s33 := by linarith only [E 0 1, E 0 0, e0]
  refine ⟨cancel (by linarith only [hJ, e0]), ?_, ?_⟩
  · rw [show ((rePart c X, 0) : Jets W) = c.re • (rePart 1 X, 0) - c.im • (rePart (-.I) X, 0) by ext <;> simp, map_sub, map_smul, map_smul, h1, h2]; simp
  · rw [map_sub, map_smul, S 0 0 1 (jet L x).1 (by simp), S c.re (-c.im) 1 _ (by simp [sub_eq_add_neg]), Complex.normSq_apply, smul_eq_mul]; ring

theorem entry_jets [FiniteDimensional ℝ W] (H : Submodule ℝ (Jets W)) (X : W →L[ℝ] ℂ) {L q : W → ℝ} {x : W} (s : ContDiffAt ℝ 2 L x) (sq : ContDiff ℝ ∞ q) (pos : ∀ y, 0 < q y)
    (eq : ∀ᶠ y in 𝓝 x, q y = exp (2 * L y)) (h : ∀ φ, RegularLine K φ → ContDiffAt ℝ 2 (fun y => ∫ w, φ w • (‖w - X y‖ ^ 2 + q y)⁻¹) x → jet (fun y => ∫ w, φ w • (‖w - X y‖ ^ 2 + q y)⁻¹) x ∈ H) (c) :
    jet L x ∈ H ∧ (rePart c X, 0) ∈ H ∧ square (rePart c X + (jet L x).1) - (Complex.normSq c * exp (2 * L x) + 1) • square (jet L x).1 ∈ H := by
  simp only [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff H, ← forall₂_and]
  intro Λ m
  have sm : ContDiff ℝ ∞ fun z : ℂ × W => (‖z.1 - X z.2‖ ^ 2 + q z.2)⁻¹ := .inv (.add (.norm_sq ℝ (by fun_prop)) (by fun_prop)) fun z => by have := pos z.2; positivity
  have mean {φ : ℂ → ℝ} (b : Bump φ) := jet_mean (F := fun w y => (‖w - X y‖ ^ 2 + q y)⁻¹) b.continuous b.2 sm x
  obtain ⟨lim, end'⟩ := kernel_jet Λ.toContinuousLinearMap X s (fun w => Λ.toContinuousLinearMap (jet (fun y => (‖w - X y‖ ^ 2 + q y)⁻¹) x)) fun w => congrArg _ (jet_congr (eq.mono fun y e => by simp only [e]))
  refine end' (eq_zero_of_regular (K := K) (Λ.toContinuousLinearMap.continuous.comp (mean .zero).2.1) lim fun φ r => ?_) c
  obtain ⟨a, b, e⟩ := mean r.bump
  have z : Λ.toContinuousLinearMap _ = 0 := (Submodule.mem_dualAnnihilator _).1 m _ (h φ r a)
  have i : Integrable fun w => φ w • jet (fun y => (‖w - X y‖ ^ 2 + q y)⁻¹) x := (r.bump.continuous.smul b).integrable_of_hasCompactSupport r.bump.2.smul_right
  rw [e, ← ContinuousLinearMap.integral_comp_comm _ i] at z
  simpa only [map_smul, smul_eq_mul] using z

end Abstract

def IsMain (x : Point n) (f : Point n → ℝ) : Prop := ContDiffAt ℝ 2 f x ∧ ∃ t φ, Regular x.2.1 (order n + 1) φ ∧ f = mainTerm t φ

def harmonic (x : Point n) : Submodule ℝ (Jets (Point n)) := .span ℝ ((jet · x) '' {f | IsMain x f})

def entryG (ξ t : Vec n) : Point n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨fun y => ξ ⬝ᵥ act t y.1, by simp⟩, by simp⟩

def entryP (ξ : Vec n) : Point n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨fun y => ξ ⬝ᵥ y.2.1, by simp⟩, by simp⟩

def entryA (t : Vec n) : Point n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨fun y => y.2.2 ⬝ᵥ t, by simp⟩, by simp⟩

@[simp] theorem entryG_apply (ξ t : Vec n) (y) : entryG ξ t y = ξ ⬝ᵥ (Matrix.of y.1).mulVec t := rfl

@[simp] theorem entryP_apply (ξ : Vec n) (y) : entryP ξ y = ξ ⬝ᵥ y.2.1 := rfl

@[simp] theorem entryA_apply (t : Vec n) (y) : entryA t y = y.2.2 ⬝ᵥ t := rfl

variable {x : Point n}

theorem mem_harmonic {f : Point n → ℝ} {t Φ} (s : ContDiffAt ℝ 2 f x) (r : Regular x.2.1 (order n + 1) Φ) (c : ℝ) {k : ℝ} (ne : k ≠ 0) (e : mainTerm t Φ =ᶠ[𝓝 x] fun y => c + k * f y) :
    jet f x ∈ harmonic x := by
  have : jet (mainTerm t Φ) x ∈ harmonic x := Submodule.subset_span ⟨_, ⟨.congr_of_eventuallyEq (by fun_prop) e, t, Φ, r, rfl⟩, rfl⟩
  rwa [jet_congr e, jet_add (by fun_prop) (by fun_prop), jet_const, zero_add, jet_const_mul s, Submodule.smul_mem_iff _ ne] at this

theorem period_mem (e : ξ ⬝ᵥ x.2.1 = 1) : jet (fun y => log ‖entryP ξ y‖) x ∈ harmonic x := by
  have ne : x.2.1 ≠ 0 := fun z => by simp [z] at e
  obtain ⟨φ, r, one⟩ := exists_regular ne (order n + 1) (contDiff_const (c := 1)) 0
  obtain ⟨Φ, r, ev⟩ := (r.line ne).extend e 0
  have base := ev.self_of_nhds.2
  refine mem_harmonic (t := 0) (jet_log _ (by simp [e])).1 r (pole Φ 0 x.2.1) (k := -1) (by simp) ?_
  filter_upwards [((show Continuous fun y : Point n => ((0 : Vec n), y.2.1) by fun_prop).tendsto x).eventually ev] with y ⟨z, h⟩
  dsimp only at base z h
  have : pole Φ 0 y.2.1 = pole Φ 0 ((ξ ⬝ᵥ y.2.1) • x.2.1) := by simp only [pole, sliced, blur, ← Complex.coe_smul, smul_smul, h, base, e, mul_one, mul_assoc]
  rw [mainTerm, if_pos rfl, this, pole_smul r.bump _ ne z, show Φ 0 = 1 by simpa [one 0] using base 0]; simp [sub_eq_add_neg]

theorem entry_mem (e : ξ ⬝ᵥ x.2.1 = 1) {t : Atom n} (ne : alphaAt x t ≠ 0) (c : ℂ) :
    jet (fun y => log ‖entryA (atomVec t) y‖) x ∈ harmonic x ∧ (rePart c (entryG ξ (atomVec t)), 0) ∈ harmonic x ∧
    square (rePart c (entryG ξ (atomVec t)) + (rePart 1 (entryP ξ) + rePart (alphaAt x t)⁻¹ (entryA (atomVec t)))) -
      (Complex.normSq (c * alphaAt x t) + 1) • square (rePart 1 (entryP ξ) + rePart (alphaAt x t)⁻¹ (entryA (atomVec t))) ∈ harmonic x := by
  have np : entryP ξ x ≠ 0 := by simp [e]
  obtain ⟨s1, d1, -⟩ := jet_log _ np
  obtain ⟨s2, d2, -⟩ := jet_log (x := x) (entryA (atomVec t)) ne
  let q (y : Point n) := ‖entryP ξ y * entryA (atomVec t) y‖ ^ 2
  have sq : ContDiff ℝ ∞ q := .norm_sq ℝ (by fun_prop)
  have q0 : 0 < q x := pow_pos (norm_pos_iff.2 (mul_ne_zero np ne)) 2
  have ev : ∀ᶠ y in 𝓝 x, expNegInvGlue (q x / 2 - q y) = 0 ∧ q y = exp (2 * (log ‖entryP ξ y‖ + log ‖entryA (atomVec t) y‖)) ∧ alphaAt y t ≠ 0 := by
    filter_upwards [sq.continuous.continuousAt.eventually_const_le (half_lt_self q0), (entryP ξ).continuous.continuousAt.eventually_ne np, (entryA (atomVec t)).continuous.continuousAt.eventually_ne (x := x) ne] with y a b c
    exact ⟨expNegInvGlue.zero_of_nonpos (by linarith), by rw [two_mul, exp_add, exp_add, exp_log (norm_pos_iff.2 b), exp_log (norm_pos_iff.2 c), ← norm_mul]; exact pow_two _, c⟩
  obtain ⟨a, b, d⟩ := entry_jets (K := order n + 1) (harmonic x) (entryG ξ (atomVec t)) (s1.add s2) (q := fun y => q y + expNegInvGlue (q x / 2 - q y))
    (sq.add (expNegInvGlue.contDiff.comp (contDiff_const.sub sq))) (fun y => by
      obtain l | l := lt_or_ge (q y) (q x / 2)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos (by linarith))
      · linarith [expNegInvGlue.nonneg (q x / 2 - q y)]) (ev.mono fun y h => by rw [h.1, add_zero, h.2.1]) (fun φ r s => by
    obtain ⟨Φ, reg, near⟩ := r.extend e (address x t)
    refine mem_harmonic (t := t) s reg 0 (k := (2 * π)⁻¹) (by positivity) ?_
    filter_upwards [ev, ((((act (atomVec t)).continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd.fst).tendsto x).eventually near] with y k ⟨z, h⟩
    replace h (ζ : ℂ) : Φ (address y t + ζ • y.2.1) = φ (ξ ⬝ᵥ address y t + ζ * ξ ⬝ᵥ y.2.1) := h ζ
    rw [mainTerm, if_neg fun z => ne (by simp [z, alphaAt]), zero_add, k.1, add_zero]
    simp only [newton, blur_eq, ← Complex.coe_smul (exp _), smul_smul, h, q, norm_mul]
    exact newton_line r.bump _ z (norm_ne_zero_iff.2 k.2.2)) c
  rw [jet_add s1 s2] at a d
  refine ⟨(Submodule.add_mem_iff_right _ (period_mem e)).1 a, b, ?_⟩
  rw [← ev.self_of_nhds.2.1, show (jet (fun y => log ‖entryP ξ y‖) x + jet (fun y => log ‖entryA (atomVec t) y‖) x).1 = rePart 1 (entryP ξ) + rePart (alphaAt x t)⁻¹ (entryA (atomVec t)) from
    ContinuousLinearMap.ext fun v => by
      simp only [Prod.fst_add, ContinuousLinearMap.add_apply, d1, d2]; simp only [rePart_apply, entryP_apply, e, div_eq_inv_mul, inv_one]; rfl] at d
  simpa only [q, entryP_apply, e, one_mul, Complex.sq_norm, map_mul, map_one, entryA_apply, alphaAt] using d

end FormsAsCovers.Infinity.Unit
