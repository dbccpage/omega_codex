import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
def TwoSidedLaplaceTransform (D : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u : ℝ, D u * cexp (s * u)
theorem exp_img : Real.exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ, Real.range_exp]
theorem sub_int (F : ℝ → ℂ) : ∫ y in Ioi (0 : ℝ), F y = ∫ u : ℝ, (Real.exp u : ℂ) * F (Real.exp u) := by
  have := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
  rw [exp_img] at this
  rw [this, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [abs_of_pos (Real.exp_pos u)]
theorem sub_intble (F : ℝ → ℂ) : IntegrableOn F (Ioi 0) ↔ Integrable fun u : ℝ => (Real.exp u : ℂ) * F (Real.exp u) := by
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn F
  rw [exp_img] at this
  rw [this, integrableOn_univ]
  refine integrable_congr (Eventually.of_forall fun u => ?_)
  simp [abs_of_pos (Real.exp_pos u)]
theorem key (D : ℝ → ℂ) (s : ℂ) (u : ℝ) : (Real.exp u : ℂ) * (((Real.exp u : ℝ) : ℂ) ^ (s - 1) • D (Real.log (Real.exp u))) =
    D u * cexp (s * u) := by
  have h : (((Real.exp u : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  rw [Real.log_exp, cpow_def_of_ne_zero h, ← ofReal_log (Real.exp_pos u).le, Real.log_exp, smul_eq_mul, ofReal_exp]
  rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm (D u)]
  congr 2
  ring
theorem pw {D : ℝ → ℂ} {R : ℂ → ℂ} {a σ K : ℝ} (h : CellEstimates.ExpPolynomialsAndLatticeHeights.Strip R a σ K) (hab : a ≤ σ) (Dc : Continuous D)
    (Di : Integrable fun u : ℝ => D u * cexp ((σ : ℂ) * u)) (he : ∀ τ : ℝ, TwoSidedLaplaceTransform D (σ + τ * I) = R (σ + τ * I)) :
    ∃ M : ℝ, ∀ u : ℝ, ‖D u‖ ≤ M * Real.exp (-a * u) := by
  let d : ℝ → ℂ := fun y => D (Real.log y)
  have mc : MellinConvergent d σ := by
    unfold MellinConvergent
    rw [sub_intble]
    simpa only [d, key] using Di
  have me : ∀ s, mellin d s = TwoSidedLaplaceTransform D s := fun s => by
    unfold mellin TwoSidedLaplaceTransform
    rw [sub_int]
    simp only [d, key]
  have vi : VerticalIntegrable (mellin d) σ := by
    unfold VerticalIntegrable
    simp only [me, he]
    exact h.line_int hab le_rfl
  obtain ⟨M, hM⟩ := h.invM_bd le_rfl hab
  have inv : ∀ u : ℝ, D u = CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral σ R (Real.exp (-u)) := fun u => by
    have y := Real.exp_pos u
    have := mellinInv_mellin_eq σ d y mc vi
      ((Dc.continuousAt).comp (Real.continuousAt_log y.ne'))
    simp only [d, Real.log_exp] at this
    rw [← this, mellinInv, CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral]
    simp only [me, he, smul_eq_mul, real_smul]
    push_cast
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only
    congr 1
    have h1 : (cexp (u : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have l1 : Complex.log (cexp (u : ℂ)) = u := by
      rw [← ofReal_exp, ← ofReal_log (Real.exp_pos u).le, Real.log_exp]
    have l2 : Complex.log (cexp (-(u : ℂ))) = -u := by
      rw [← ofReal_neg, ← ofReal_exp, ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_neg]
    rw [l1, l2]
    congr 1
    ring
    exact (me _).trans (he τ)
  refine ⟨M, fun u => ?_⟩
  rw [inv u]
  refine (hM _ (Real.exp_pos _)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  congr 2
  ring
theorem int2 {f : ℝ → ℂ} (c : Continuous f) {δ₁ δ₂ C₁ C₂ : ℝ} (h : 0 < δ₁) (h' : 0 < δ₂) (h1 : ∀ u ≤ 0, ‖f u‖ ≤ C₁ * Real.exp (δ₁ * u))
    (h2 : ∀ u, 0 < u → ‖f u‖ ≤ C₂ * Real.exp (-δ₂ * u)) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_exp_mul_Iic h 0).const_mul C₁).mono' c.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun u hu => h1 u hu))
  · exact ((exp_neg_integrableOn_Ioi 0 h').const_mul C₂).mono' c.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => by
        have := h2 u hu; simpa using this))
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
section
open Complex MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
def gw (w : ℂ) (v : ℝ) : ℂ := cexp (-(1 / 4) * (v : ℂ) ^ 2 + w * v)
theorem continuous_gaussianWeight (w) : Continuous (gw w) := by unfold gw; fun_prop
theorem integrable_gaussianWeight (w) : Integrable (gw w) := by
  have := integrable_cexp_quadratic' (b := -(1 / 4)) (by norm_num) w 0
  have e : gw w = fun x : ℝ => cexp (-(1 / 4) * (x : ℂ) ^ 2 + w * x + 0) := funext fun v => by simp only [add_zero, gw]
  rw [e]
  exact this
def γ : ℂ := ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ)
theorem γ_ne : γ ≠ 0 := by
  unfold γ
  rw [Ne, cpow_eq_zero_iff]
  have := Real.pi_pos.ne'
  simp [this]
theorem integral_gw_eq_mul_cexp_sq (w) : ∫ v, gw w v = γ * cexp (w ^ 2) := by
  have := integral_cexp_quadratic (b := -(1 / 4)) (by norm_num) w 0
  simp only [add_zero, neg_neg] at this
  unfold gw γ
  rw [this]
  congr 2
  ring
theorem gw_mul_cexp (w z : ℂ) (v : ℝ) : gw w v * cexp (z * v) = gw (w + z) v := by
  unfold gw
  rw [← Complex.exp_add]
  congr 1
  ring
theorem hasDerivAt_gw (w : ℂ) (v : ℝ) : HasDerivAt (gw w) ((-(1 / 2) * (v : ℂ) + w) * gw w v) v := by
  unfold gw
  have h : HasDerivAt (fun v : ℝ => -(1 / 4) * (v : ℂ) ^ 2 + w * v) (-(1 / 2) * (v : ℂ) + w) v := by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := ofRealCLM.hasDerivAt
    have := ((h1.pow 2).const_mul (-(1 / 4) : ℂ)).add (h1.const_mul w)
    refine this.congr_deriv ?_
    norm_num
    ring
  have := h.cexp
  rw [mul_comm] at this
  exact this
theorem pow_int (n : ℕ) : ∀ w, Integrable fun v : ℝ => (v : ℂ) ^ n * gw w v := by
  induction n with
  | zero => intro w; simpa using integrable_gaussianWeight w
  | succ n ih =>
    intro w
    refine ((ih (w + 1)).norm.add (ih (w - 1)).norm).mono' (by have := continuous_gaussianWeight w; fun_prop) (Eventually.of_forall fun v => ?_)
    have e1 := gw_mul_cexp w 1 v
    have e2 := gw_mul_cexp w (-1) v
    rw [← sub_eq_add_neg] at e2
    simp only [Pi.add_apply]
    rw [← e1, ← e2]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
    have n1 : ‖cexp (1 * (v : ℂ))‖ = Real.exp v := by
      rw [Complex.norm_exp]; simp
    have n2 : ‖cexp (-1 * (v : ℂ))‖ = Real.exp (-v) := by
      rw [Complex.norm_exp]; simp
    rw [n1, n2]
    have : |v| ≤ Real.exp v + Real.exp (-v) := by
      rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · have := Real.add_one_le_exp v; have := Real.exp_pos (-v); linarith
      · have := Real.add_one_le_exp (-v); have := Real.exp_pos v; linarith
    have p : 0 ≤ |v| ^ n * ‖gw w v‖ := by positivity
    nlinarith
theorem poly_int (q : ℂ[X]) (w) : Integrable fun v : ℝ => q.eval (v : ℂ) * gw w v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun v => by simp [add_mul])
  | monomial n a =>
    simpa [mul_assoc] using (pow_int n w).const_mul a
theorem poly_cont (q : ℂ[X]) (w) : Continuous fun v : ℝ => q.eval (v : ℂ) * gw w v :=
  (q.continuous.comp continuous_ofReal).mul (continuous_gaussianWeight w)
def Tr (q : ℂ[X]) (w : ℂ) : ℂ := ∫ v : ℝ, q.eval (v : ℂ) * gw w v
theorem Tr_add (p q w) : Tr (p + q) w = Tr p w + Tr q w := by
  unfold Tr
  rw [← integral_add (poly_int p w) (poly_int q w)]
  simp [add_mul]
theorem Tr_C_mul (a : ℂ) (q w) : Tr (C a * q) w = a * Tr q w := by
  unfold Tr
  rw [← integral_const_mul]
  simp [mul_assoc]
theorem Tr_step (q : ℂ[X]) (w : ℂ) : Tr (derivative q + (C w - C (1 / 2) * X) * q) w = 0 := by
  have hq : ∀ v : ℝ, HasDerivAt (fun v : ℝ => q.eval (v : ℂ)) ((derivative q).eval (v : ℂ)) v := fun v => by
    have := (q.hasDerivAt (v : ℂ)).comp_ofReal
    exact this
  have := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun v : ℝ => q.eval (v : ℂ) * gw w v)
    (f' := fun v : ℝ => (derivative q + (C w - C (1 / 2) * X) * q).eval (v : ℂ) * gw w v)
    (fun v => by
      refine ((hq v).mul (hasDerivAt_gw w v)).congr_deriv ?_
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
      ring) (poly_int _ w) (poly_int q w)
  exact this
theorem ex_poly (x : ℂ) (p : ℂ[X]) : ∃ q : ℂ[X], ∀ s, Tr q (x - s) = p.eval s * cexp ((s - x) ^ 2) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨C (a / γ), fun s => ?_⟩
    have : Tr 1 (x - s) = γ * cexp ((s - x) ^ 2) := by
      unfold Tr
      simp only [eval_one, one_mul]
      rw [integral_gw_eq_mul_cexp_sq]
      congr 2
      ring
    have e := Tr_C_mul (a / γ) 1 (x - s)
    rw [mul_one] at e
    rw [e, this, eval_C]
    field_simp [γ_ne]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun s => by rw [Tr_add, ha, hb, eval_add, add_mul]⟩
  | monomial n a h =>
    obtain ⟨q, hq⟩ := h
    refine ⟨derivative q + (C x - C (1 / 2) * X) * q, fun s => ?_⟩
    have := Tr_step q (x - s)
    have e : derivative q + (C (x - s) - C (1 / 2) * X) * q = (derivative q + (C x - C (1 / 2) * X) * q) + C (-s) * q := by
      simp only [C_sub, C_neg]
      ring
    rw [e, Tr_add, Tr_C_mul, hq] at this
    rw [eq_neg_of_add_eq_zero_left this]
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
    ring
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
section
open Complex MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
def IncompleteGaussianIntegral (u : ℝ) : ℂ := ∫ v in Iic u, gw 0 v
def B0 (u : ℝ) : ℂ := ∫ v in Ioi u, gw 0 v
theorem B_add (u) : IncompleteGaussianIntegral u + B0 u = γ := by
  have := intervalIntegral.integral_Iic_add_Ioi (integrable_gaussianWeight 0).integrableOn (integrable_gaussianWeight 0).integrableOn (b := u)
  unfold IncompleteGaussianIntegral B0
  rw [this, integral_gw_eq_mul_cexp_sq]
  simp
theorem hasDerivAt_Bc (u) : HasDerivAt IncompleteGaussianIntegral (gw 0 u) u := by
  have e : IncompleteGaussianIntegral = fun u => IncompleteGaussianIntegral 0 + ∫ v in (0 : ℝ)..u, gw 0 v := funext fun u => by
    have := intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianWeight 0).integrableOn (integrable_gaussianWeight 0).integrableOn (a := 0) (b := u)
    rw [← this]
    unfold IncompleteGaussianIntegral
    ring
  rw [e]
  exact ((continuous_gaussianWeight 0).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add _
theorem B0_deriv (u) : HasDerivAt B0 (-gw 0 u) u := by
  have e : B0 = fun u => γ - IncompleteGaussianIntegral u := funext fun u => by rw [← B_add u]; ring
  rw [e]
  exact (hasDerivAt_Bc u).const_sub _
theorem B0_cont : Continuous B0 := continuous_iff_continuousAt.2 fun u => (B0_deriv u).continuousAt
theorem tail {S : Set ℝ} (m : MeasurableSet S) (k u : ℝ) (h : ∀ v ∈ S, k * v ≤ k * u) :
    ‖∫ v in S, gw 0 v‖ ≤ (∫ v, ‖gw (-k : ℝ) v‖) * Real.exp (k * u) := by
  have i := (integrable_gaussianWeight ((-k : ℝ) : ℂ)).norm
  calc _ ≤ ∫ v in S, ‖gw 0 v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in S, ‖gw (-k : ℝ) v‖ * Real.exp (k * u) := by
        refine setIntegral_mono_on (integrable_gaussianWeight 0).norm.integrableOn (i.mul_const _).integrableOn m fun v hv => ?_
        have := gw_mul_cexp ((-k : ℝ) : ℂ) (k : ℝ) v
        have e : ((-k : ℝ) : ℂ) + (k : ℂ) = 0 := by push_cast; ring
        rw [e] at this
        rw [← this, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Complex.norm_exp]
        simp only [← ofReal_mul, ofReal_re]
        exact Real.exp_le_exp.2 (h v hv)
    _ ≤ ∫ v, ‖gw (-k : ℝ) v‖ * Real.exp (k * u) :=
        setIntegral_le_integral (i.mul_const _) (Eventually.of_forall fun v => by positivity)
    _ = _ := integral_mul_const _ _
theorem norm_Bc_le_mul_exp {k : ℝ} (hk : 0 ≤ k) : ∃ C, ∀ u, ‖IncompleteGaussianIntegral u‖ ≤ C * Real.exp (k * u) :=
  ⟨_, fun u => tail measurableSet_Iic k u fun v hv => mul_le_mul_of_nonneg_left hv hk⟩
theorem B0_bd {m : ℝ} (hm : 0 ≤ m) : ∃ C, ∀ u, ‖B0 u‖ ≤ C * Real.exp (-m * u) :=
  ⟨_, fun u => tail measurableSet_Ioi (-m) u fun v hv => by
    have : u ≤ v := le_of_lt hv
    nlinarith⟩
theorem B_int {w : ℂ} (hw : 0 < w.re) : Integrable fun u : ℝ => B0 u * cexp (w * u) := by
  obtain ⟨C₁, h₁⟩ := B0_bd (m := 0) le_rfl
  obtain ⟨C₂, h₂⟩ := B0_bd (m := w.re + 1) (by linarith)
  have nn : ∀ u : ℝ, ‖cexp (w * u)‖ = Real.exp (w.re * u) := fun u => by
    rw [Complex.norm_exp]; simp
  refine int2 (C₁ := C₁) (C₂ := C₂) (δ₁ := w.re) (δ₂ := 1) (B0_cont.mul (by fun_prop)) hw one_pos (fun u _ => ?_) fun u _ => ?_
  · rw [norm_mul, nn]
    have := h₁ u
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  · rw [norm_mul, nn]
    refine (mul_le_mul_of_nonneg_right (h₂ u) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
theorem B_lap {w : ℂ} (hw : 0 < w.re) : w * ∫ u : ℝ, B0 u * cexp (w * u) = γ * cexp (w ^ 2) := by
  have i := B_int hw
  have d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => B0 u * cexp (w * u)) (-gw w u + w * (B0 u * cexp (w * u))) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => w * (u : ℂ)) w u := by
      simpa using (ofRealCLM.hasDerivAt (x := u)).const_mul w
    refine ((B0_deriv u).mul h1.cexp).congr_deriv ?_
    have := gw_mul_cexp 0 w u
    rw [zero_add] at this
    rw [← this]
    ring
  have := integral_eq_zero_of_hasDerivAt_of_integrable d ((integrable_gaussianWeight w).neg.add (i.const_mul w)) i
  have e := integral_add (f := fun x : ℝ => -gw w x) (g := fun x : ℝ => w * (B0 x * cexp (w * x))) (integrable_gaussianWeight w).neg (i.const_mul w)
  rw [e, integral_neg, integral_const_mul, integral_gw_eq_mul_cexp_sq] at this
  linear_combination this
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
section
open Complex MeasureTheory Set Filter Topology
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
theorem strip {G : ℂ → ℂ} {x : ℂ} {l a b : ℝ} (Gd : DifferentiableOn ℂ G {s | l < s.re}) (hx : l + 1 < x.re) (ha : l < a)
    (eb : ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ C * Real.exp (c * |s.im|)) :
    ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (fun s => cexp ((s - x) ^ 2) * dslope G x s) a b K := by
  obtain ⟨C, c, hG⟩ := eb
  have op : IsOpen {s : ℂ | l < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have xm : x ∈ {s : ℂ | l < s.re} := by simp only [mem_setOf_eq]; linarith
  have dd : DifferentiableOn ℂ (dslope G x) {s | l < s.re} := (Complex.differentiableOn_dslope (op.mem_nhds xm)).2 Gd
  have sub : Metric.closedBall x 1 ⊆ {s : ℂ | l < s.re} := fun s hs => by
    have h1 : |s.re - x.re| ≤ ‖s - x‖ := by simpa using Complex.abs_re_le_norm (s - x)
    have h2 : ‖s - x‖ ≤ 1 := by simpa [dist_eq_norm] using hs
    have := (abs_le.1 (h1.trans h2)).1
    simp only [mem_setOf_eq]; linarith
  obtain ⟨D₀, hD⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn (dd.continuousOn.mono sub)
  have bdd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖dslope G x s‖ ≤ (|D₀| + ‖G x‖ + |C|) * Real.exp (|c| * |s.im|) := fun s h1 h2 => by
    have e1 : 1 ≤ Real.exp (|c| * |s.im|) := Real.one_le_exp (by positivity)
    have e2 : Real.exp (c * |s.im|) ≤ Real.exp (|c| * |s.im|) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))
    have e3 : ‖G s‖ ≤ |C| * Real.exp (|c| * |s.im|) := (hG s h1 h2).trans
      (mul_le_mul (le_abs_self C) e2 (Real.exp_pos _).le (abs_nonneg _))
    have p0 : 0 ≤ |D₀| := abs_nonneg _
    have p1 : 0 ≤ ‖G x‖ := norm_nonneg _
    have p2 : 0 ≤ |C| := abs_nonneg _
    by_cases hs : ‖s - x‖ ≤ 1
    · have := hD s (by simpa [dist_eq_norm] using hs)
      nlinarith [le_abs_self D₀, Real.exp_pos (|c| * |s.im|)]
    · have ne : s ≠ x := fun e => hs (by simp [e])
      rw [dslope_of_ne _ ne, slope_def_field, norm_div]
      have h3 : 1 ≤ ‖s - x‖ := (not_le.1 hs).le
      refine (div_le_self (norm_nonneg _) h3).trans ((norm_sub_le _ _).trans ?_)
      nlinarith [Real.exp_pos (|c| * |s.im|)]
  set W := (|a| + |b| + |x.re|) ^ 2
  set C₃ := |D₀| + ‖G x‖ + |C|
  have C₃0 : 0 ≤ C₃ := by positivity
  refine ⟨2 * C₃ * Real.exp (W + (|c| + 1) ^ 2 / 2 + x.im ^ 2), ?_, ?_, fun s h1 h2 => ?_⟩
  · refine ContinuousOn.mul (by fun_prop) (dd.continuousOn.mono fun s hs => ?_)
    have h1 : a ≤ s.re := hs.1
    exact show l < s.re by linarith
  · refine DifferentiableOn.mul (by fun_prop) (dd.mono fun s hs => ?_)
    have h1 : a < s.re := hs.1
    exact show l < s.re by linarith
  · set T := |s.im|
    have hT : 0 ≤ T := abs_nonneg _
    have hT2 : T ^ 2 = s.im ^ 2 := sq_abs _
    have n1 : ‖cexp ((s - x) ^ 2)‖ = Real.exp ((s.re - x.re) ^ 2 - (s.im - x.im) ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [pow_two]
    have w : (s.re - x.re) ^ 2 ≤ W := by
      have : |s.re - x.re| ≤ |a| + |b| + |x.re| := by
        refine (abs_sub _ _).trans ?_
        have : |s.re| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
        linarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have sq : (1 + T) ^ 2 ≤ 2 * Real.exp T := by
      have := Real.quadratic_le_exp_of_nonneg hT
      nlinarith
    rw [norm_mul, n1]
    calc _ ≤ Real.exp ((s.re - x.re) ^ 2 - (s.im - x.im) ^ 2) * (C₃ * Real.exp (|c| * T)) * (2 * Real.exp T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (bdd s (by linarith [h1]) h2) (Real.exp_pos _).le) sq (by positivity) (by positivity)
      _ = 2 * C₃ * Real.exp ((s.re - x.re) ^ 2 - (s.im - x.im) ^ 2 + |c| * T + T) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [sq_nonneg (s.im - 2 * x.im), sq_nonneg (T - (|c| + 1))]
end RankinSelbergTheory.PoleAnalysis.ComplexMellinTransform
end
end
