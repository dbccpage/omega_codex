import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.CuspidalPairing
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.BochnerFactorisation
section
open MeasureTheory Filter Topology Complex
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {L : X → ℝ}

def Fn (m : Measure X) (L : X → ℝ) (n : ℕ) (w : ℂ) : ℂ := ∫ a, (L a : ℂ) ^ n * exp (w * L a) ∂m

theorem pow_le_exp {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (k : ℕ) :
    t ^ k ≤ k ! / δ ^ k * Real.exp (δ * t) := by
  have h := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) k
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h, pow_pos hδ k]

theorem integrable_exp_mul_of_lintegral_ne_top (hL : Measurable L) {y : ℝ} (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) :
    Integrable (fun a => Real.exp (y * L a)) m := by
  refine ⟨(by fun_prop : Measurable fun a => Real.exp (y * L a)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun a => (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.2 hy

theorem norm_term (a : X) (n : ℕ) (w : ℂ) :
    ‖(L a : ℂ) ^ n * exp (w * L a)‖ = |L a| ^ n * Real.exp (w.re * L a) := by
  rw [norm_mul, norm_pow, norm_exp, Complex.norm_real, Real.norm_eq_abs]
  congr 2
  simp

theorem bound_term (hL0 : ∀ a, 0 ≤ L a) {y δ : ℝ} (hδ : 0 < δ) (a : X) (n : ℕ) {w : ℂ}
    (hw : w.re ≤ y - δ) : ‖(L a : ℂ) ^ n * exp (w * L a)‖ ≤ n ! / δ ^ n * Real.exp (y * L a) := by
  rw [norm_term, abs_of_nonneg (hL0 a)]
  calc L a ^ n * Real.exp (w.re * L a) ≤ (n ! / δ ^ n * Real.exp (δ * L a)) * Real.exp ((y - δ) * L a) :=
        mul_le_mul (pow_le_exp (hL0 a) hδ n) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hw (hL0 a)))
          (Real.exp_pos _).le (by positivity)
    _ = n ! / δ ^ n * Real.exp (y * L a) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem int_term (hL : Measurable L) (hL0 : ∀ a, 0 ≤ L a) {y : ℝ}
    (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) (n : ℕ) {w : ℂ} (hw : w.re < y) :
    Integrable (fun a => (L a : ℂ) ^ n * exp (w * L a)) m := by
  have hδ : 0 < y - w.re := by linarith
  refine ((integrable_exp_mul_of_lintegral_ne_top hL hy).const_mul (n ! / (y - w.re) ^ n)).mono' (by fun_prop) (Eventually.of_forall fun a => ?_)
  exact bound_term hL0 hδ a n (by linarith)

theorem hasDeriv_Fn (hL : Measurable L) (hL0 : ∀ a, 0 ≤ L a) {y : ℝ}
    (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) (n : ℕ) {w₀ : ℂ} (hw : w₀.re < y) :
    HasDerivAt (Fn m L n) (Fn m L (n + 1) w₀) w₀ := by
  set δ := (y - w₀.re) / 2 with hδd
  have hδ : 0 < δ := by rw [hδd]; linarith
  have hball : ∀ w ∈ Metric.ball w₀ δ, w.re ≤ y - δ := fun w hw' => by
    have := (abs_re_le_norm (w - w₀)).trans_lt (by simpa [dist_eq] using hw')
    simp only [sub_re] at this
    linarith [le_abs_self (w.re - w₀.re)]
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun w a => (L a : ℂ) ^ n * exp (w * L a))
    (F' := fun w a => (L a : ℂ) ^ (n + 1) * exp (w * L a))
    (bound := fun a => (n + 1)! / δ ^ (n + 1) * Real.exp (y * L a))
    (Metric.ball_mem_nhds w₀ hδ) (Eventually.of_forall fun w => by fun_prop)
    (int_term hL hL0 hy n hw) (by fun_prop)
    (Eventually.of_forall fun a w hw' => bound_term hL0 hδ a (n + 1) (hball w hw'))
    ((integrable_exp_mul_of_lintegral_ne_top hL hy).const_mul _) (Eventually.of_forall fun a w _ => by
      have h1 := ((hasDerivAt_id w).mul_const (L a : ℂ)).cexp.const_mul ((L a : ℂ) ^ n)
      simp only [id, one_mul] at h1
      exact h1.congr_deriv (by ring))
  exact this.2

theorem iter_Fn (hL : Measurable L) (hL0 : ∀ a, 0 ≤ L a) {y : ℝ}
    (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) (n : ℕ) :
    ∀ w : ℂ, w.re < y → iteratedDeriv n (Fn m L 0) w = Fn m L n w := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    have U : IsOpen {w : ℂ | w.re < y} := isOpen_lt continuous_re continuous_const
    have ev : iteratedDeriv n (Fn m L 0) =ᶠ[𝓝 w] Fn m L n :=
      eventually_of_mem (U.mem_nhds hw) fun z hz => ih z hz
    rw [ev.deriv_eq]
    exact (hasDeriv_Fn hL hL0 hy n hw).deriv

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open MeasureTheory Filter Topology Complex
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {L : X → ℝ}

theorem int_real (hL : Measurable L) (hL0 : ∀ a, 0 ≤ L a) {y : ℝ}
    (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) (n : ℕ) {c : ℝ} (hc : c < y) :
    Integrable (fun a => L a ^ n * Real.exp (c * L a)) m := by
  have := (int_term hL hL0 hy n (w := (c : ℂ)) (by simpa using hc)).norm
  refine this.congr (Eventually.of_forall fun a => ?_)
  simp only [norm_term, ofReal_re, abs_of_nonneg (hL0 a)]

theorem landau (hL : Measurable L) (hL0 : ∀ a, 0 ≤ L a) {c y r : ℝ} (hcy : c < y)
    (hy : ∫⁻ a, ENNReal.ofReal (Real.exp (y * L a)) ∂m ≠ ⊤) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z (Metric.ball (c : ℂ) r))
    (he : ∀ᶠ w in 𝓝 (c : ℂ), ∫ a, exp (w * L a) ∂m = Z w) {x : ℝ} (hcx : c ≤ x) (hxr : x < c + r) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (x * L a)) ∂m ≠ ⊤ := by
  have hz : (x : ℂ) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have T := Complex.hasSum_taylorSeries_on_ball hZ hz
  have he' : Fn m L 0 =ᶠ[𝓝 (c : ℂ)] Z := he.mono fun w hw => by simpa [Fn] using hw
  set a : ℕ → ℝ := fun n => ∫ b, L b ^ n * Real.exp (c * L b) ∂m with ha
  have D : ∀ n, iteratedDeriv n Z c = (a n : ℂ) := fun n => by
    rw [← he'.iteratedDeriv_eq n, iter_Fn hL hL0 hy n (c : ℂ) (by simpa using hcy), Fn, ha]
    simp only
    rw [← integral_complex_ofReal]
    congr 1; ext b; push_cast [ofReal_exp]; ring_nf
  set t : ℕ → ℝ := fun n => (n ! : ℝ)⁻¹ * ((x - c) ^ n * a n) with ht
  have T' : HasSum (fun n => (t n : ℂ)) (Z x) := by
    refine T.congr_fun fun n => ?_
    rw [D n, ht]; simp only [smul_eq_mul]; push_cast; ring
  have Tr : HasSum t (Z x).re := by
    have := Complex.reCLM.hasSum T'
    simpa using this
  have tnn : ∀ n, 0 ≤ t n := fun n => by
    refine mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) n) ?_)
    exact integral_nonneg fun b => mul_nonneg (pow_nonneg (hL0 b) n) (Real.exp_pos _).le
  have expand : ∀ b, ENNReal.ofReal (Real.exp (x * L b)) =
      ∑' n, ENNReal.ofReal ((n ! : ℝ)⁻¹ * ((x - c) ^ n * (L b ^ n * Real.exp (c * L b)))) := by
    intro b
    have H := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((x - c) * L b)
    rw [← Real.exp_eq_exp_ℝ] at H
    have H2 := H.mul_right (Real.exp (c * L b))
    have e1 : Real.exp ((x - c) * L b) * Real.exp (c * L b) = Real.exp (x * L b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1] at H2
    rw [← H2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
    · congr 1; ext n; congr 1; rw [mul_pow]; field_simp
    · intro n
      have : 0 ≤ (x - c) * L b := mul_nonneg (by linarith) (hL0 b)
      positivity
    · exact H2.summable
  have meas : ∀ n, Measurable fun b => ENNReal.ofReal ((n ! : ℝ)⁻¹ * ((x - c) ^ n * (L b ^ n * Real.exp (c * L b)))) :=
    fun n => by fun_prop
  simp_rw [expand]
  rw [lintegral_tsum fun n => (meas n).aemeasurable]
  have each : ∀ n, ∫⁻ b, ENNReal.ofReal ((n ! : ℝ)⁻¹ * ((x - c) ^ n * (L b ^ n * Real.exp (c * L b)))) ∂m =
      ENNReal.ofReal (t n) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal, ht, ha, integral_const_mul, integral_const_mul]
    · exact ((int_real hL hL0 hy n hcy).const_mul _).const_mul _
    · exact Eventually.of_forall fun b => by
        have : 0 ≤ L b ^ n * Real.exp (c * L b) := mul_nonneg (pow_nonneg (hL0 b) n) (Real.exp_pos _).le
        have : 0 ≤ (x - c) ^ n := pow_nonneg (by linarith) n
        positivity
  simp_rw [each]
  rw [← ENNReal.ofReal_tsum_of_nonneg tnn Tr.summable]
  exact ENNReal.ofReal_ne_top

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open MeasureTheory Filter Topology Complex Set
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {L : X → ℝ}

theorem exp_le_two {l a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    Real.exp (t * l) ≤ Real.exp (a * l) + Real.exp (b * l) := by
  rcases le_total 0 l with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htb h)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hat h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem lint_restrict_le {s : Set X} {f : X → ℝ≥0∞} (h : ∫⁻ a, f a ∂m ≠ ⊤) : ∫⁻ a, f a ∂m.restrict s ≠ ⊤ :=
  ne_top_of_le_ne_top h (lintegral_mono' Measure.restrict_le_self le_rfl)

theorem landau2 (hL : Measurable L) {y₁ y₂ c r : ℝ} (h1c : y₁ < c) (hc2 : c < y₂) (hr : r ≤ c - y₁)
    (hy₁ : ∫⁻ a, ENNReal.ofReal (Real.exp (y₁ * L a)) ∂m ≠ ⊤)
    (hy₂ : ∫⁻ a, ENNReal.ofReal (Real.exp (y₂ * L a)) ∂m ≠ ⊤) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z (Metric.ball (c : ℂ) r))
    (he : ∀ᶠ w in 𝓝 (c : ℂ), ∫ a, exp (w * L a) ∂m = Z w) {x : ℝ} (hcx : c ≤ x) (hxr : x < c + r) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (x * L a)) ∂m ≠ ⊤ := by
  set P : Set X := {a | 0 ≤ L a} with hP
  have mP : MeasurableSet P := measurableSet_le measurable_const hL
  set Lp : X → ℝ := fun a => max 0 (L a)
  set Lm : X → ℝ := fun a => max 0 (-L a)
  have mLp : Measurable Lp := measurable_const.max hL
  have mLm : Measurable Lm := measurable_const.max hL.neg
  have eLp : ∀ a ∈ P, Lp a = L a := fun a ha => max_eq_right ha
  have eLm : ∀ a ∈ Pᶜ, Lm a = -L a := fun a ha => max_eq_right (by simp [hP] at ha; linarith)
  have iM : ∫⁻ a, ENNReal.ofReal (Real.exp ((-y₁) * Lm a)) ∂m.restrict Pᶜ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lint_restrict_le (s := Pᶜ) hy₁) (le_of_eq ?_)
    refine setLIntegral_congr_fun mP.compl fun a ha => ?_
    rw [eLm a ha]; ring_nf
  have dM : ∀ w : ℂ, y₁ < w.re → HasDerivAt (fun w => Fn (m.restrict Pᶜ) Lm 0 (-w))
      (-(Fn (m.restrict Pᶜ) Lm 1 (-w))) w := fun w hw => by
    have := (hasDeriv_Fn mLm (fun a => le_max_left _ _) iM 0 (w₀ := -w) (by simp; linarith)).comp w (hasDerivAt_neg w)
    simpa [Function.comp_def] using this
  have eqM : ∀ w : ℂ, Fn (m.restrict Pᶜ) Lm 0 (-w) = ∫ a in Pᶜ, exp (w * L a) ∂m := fun w => by
    simp only [Fn, pow_zero, one_mul]
    refine setIntegral_congr_fun mP.compl fun a ha => ?_
    rw [eLm a ha]; push_cast; ring_nf
  have iP : ∫⁻ a, ENNReal.ofReal (Real.exp (y₂ * Lp a)) ∂m.restrict P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lint_restrict_le (s := P) hy₂) (le_of_eq ?_)
    exact setLIntegral_congr_fun mP fun a ha => by rw [eLp a ha]
  have eqP : ∀ w : ℂ, ∫ a, exp (w * Lp a) ∂m.restrict P = ∫ a in P, exp (w * L a) ∂m := fun w =>
    setIntegral_congr_fun mP fun a ha => by rw [eLp a ha]
  have intw : ∀ w : ℂ, y₁ ≤ w.re → w.re ≤ y₂ → Integrable (fun a => exp (w * L a)) m := fun w h1 h2 => by
    refine ((integrable_exp_mul_of_lintegral_ne_top hL hy₁).add (integrable_exp_mul_of_lintegral_ne_top hL hy₂)).mono' (by fun_prop) (Eventually.of_forall fun a => ?_)
    rw [norm_exp]
    simpa using exp_le_two (l := L a) h1 h2
  set ZP : ℂ → ℂ := fun w => Z w - Fn (m.restrict Pᶜ) Lm 0 (-w)
  have hZP : DifferentiableOn ℂ ZP (Metric.ball (c : ℂ) r) := by
    refine hZ.sub fun w hw => (dM w ?_).differentiableAt.differentiableWithinAt
    have := (abs_re_le_norm (w - c)).trans_lt (by simpa [dist_eq] using hw)
    simp only [sub_re, ofReal_re] at this
    linarith [neg_abs_le (w.re - c)]
  have heP : ∀ᶠ w in 𝓝 (c : ℂ), ∫ a, exp (w * Lp a) ∂m.restrict P = ZP w := by
    have U : {w : ℂ | y₁ < w.re ∧ w.re < y₂} ∈ 𝓝 (c : ℂ) :=
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).mem_nhds
        (by simp [h1c, hc2])
    filter_upwards [he, U] with w hw hU
    simp only [ZP, eqP, eqM, ← hw]
    rw [← integral_add_compl mP (intw w hU.1.le hU.2.le)]; ring
  have AP := landau mLp (fun a => le_max_left _ _) hc2 iP hZP heP hcx hxr
  have AP' : ∫⁻ a in P, ENNReal.ofReal (Real.exp (x * L a)) ∂m ≠ ⊤ := by
    refine ne_top_of_le_ne_top AP (le_of_eq ?_)
    exact setLIntegral_congr_fun mP fun a ha => by rw [eLp a ha]
  have AM : ∫⁻ a in Pᶜ, ENNReal.ofReal (Real.exp (x * L a)) ∂m ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lint_restrict_le (s := Pᶜ) hy₁) (setLIntegral_mono' mP.compl fun a ha => ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : L a < 0 := by simpa [hP] using ha
    nlinarith
  rw [← lintegral_add_compl _ mP]
  exact ENNReal.add_ne_top.2 ⟨AP', AM⟩

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open MeasureTheory Filter Topology Complex Set
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {ℓ : X → ℝ}

theorem landauS (hℓ : Measurable ℓ) {a b c r : ℝ} (hac : a < c) (hcb : c < b) (hr : r ≤ b - c)
    (ha : ∫⁻ p, ENNReal.ofReal (Real.exp (a * ℓ p)) ∂m ≠ ⊤)
    (hb : ∫⁻ p, ENNReal.ofReal (Real.exp (b * ℓ p)) ∂m ≠ ⊤) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z (Metric.ball (c : ℂ) r))
    (he : ∀ᶠ s in 𝓝 (c : ℂ), ∫ p, exp (s * ℓ p) ∂m = Z s) {x : ℝ} (hxc : x ≤ c) (hxr : c - r < x) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (x * ℓ p)) ∂m ≠ ⊤ := by
  have key := landau2 (m := m) (L := fun p => -ℓ p) hℓ.neg (y₁ := -b) (y₂ := -a) (c := -c) (r := r)
    (by linarith) (by linarith) (by linarith)
    (by simpa only [neg_mul_neg] using hb) (by simpa only [neg_mul_neg] using ha)
    (Z := fun w => Z (-w)) ?_ ?_ (x := -x) (by linarith) (by linarith)
  · simpa only [neg_mul_neg] using key
  · intro w hw
    refine (hZ.differentiableAt ?_).comp w (differentiable_neg w) |>.differentiableWithinAt
    refine Metric.isOpen_ball.mem_nhds ?_
    have e : -w + -(c : ℂ) = -(w + c) := by ring
    simp only [Metric.mem_ball, dist_eq, sub_eq_add_neg] at hw ⊢
    push_cast at hw
    rw [e, norm_neg]; simpa using hw
  · have hc : Tendsto (fun w : ℂ => -w) (𝓝 ((-c : ℝ) : ℂ)) (𝓝 (c : ℂ)) := by
      have := (continuous_neg (G := ℂ)).tendsto ((-c : ℝ) : ℂ)
      simpa using this
    filter_upwards [hc.eventually he] with w hw
    rw [← hw]
    congr 1; ext p; congr 1; push_cast; ring

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def wt (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) (g : G K n) : ℝ≥0∞ := ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ)

theorem wt_P (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsMirabolicRationalInvariant (wt Φ σ) := fun γ hγ g => by
  simp only [wt, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem wt_N (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsAdelicUnipotentInvariant (wt Φ σ) := fun u hu g => by
  simp only [wt, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem ad_rpow_cont (σ : ℝ) : Continuous fun g : G K n => ad g ^ σ :=
  RankinSelbergTheory.ad_cont.rpow_const fun g => Or.inl (RankinSelbergTheory.ad_pos g).ne'
theorem wt_meas {Φ : AdelicRowVector K (Fin n) → ℂ} (hΦ : Continuous Φ) (σ : ℝ) : Measurable (wt Φ σ) :=
  ((hΦ.comp C2.lr_cont).enorm.measurable).mul (ad_rpow_cont σ).measurable.ennreal_ofReal

def rho (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) (g : G K n) : ℂ := Φ (lr g) * (ad g : ℂ) ^ s
theorem rho_P (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) : IsMirabolicRationalInvariant (rho Φ s) := fun γ hγ g => by
  simp only [rho, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem rho_N (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) : IsAdelicUnipotentInvariant (rho Φ s) := fun u hu g => by
  simp only [rho, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem rho_cont {Φ : AdelicRowVector K (Fin n) → ℂ} (hΦ : Continuous Φ) (s : ℂ) : Continuous (rho Φ s) :=
  (hΦ.comp C2.lr_cont).mul (EqualRankIntegral.ad_cpow_cont s)
theorem enorm_cpow_ad (g : G K n) (s : ℂ) : ‖((ad g : ℝ) : ℂ) ^ s‖ₑ = ENNReal.ofReal (ad g ^ s.re) := by
  rw [← ofReal_norm, EqualRankIntegral.norm_cpow_ad]
theorem rho_enorm (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) (g : G K n) : ‖rho Φ s g‖ₑ = wt Φ s.re g := by
  rw [rho, enorm_mul, enorm_cpow_ad, wt]

theorem enorm_star (φ : G K n → ℂ) (g : G K n) : ‖(star φ) g‖ₑ = ‖φ g‖ₑ := by
  rw [Pi.star_apply, ← ofReal_norm, ← ofReal_norm, norm_star]

theorem rankinSelbergIntegral_star_eq_whittaker_integral (hn : 0 < n) {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP DN : Set (G K n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    (hN : IsRationalFundamentalDomain 0 μ DN) {φ : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {Φ : AdelicRowVector K (Fin n) → ℂ} (hΦ : Continuous Φ) (s : ℂ)
    (hfin : ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * wt Φ s.re g ∂μ ≠ ∞) :
    ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * wt Φ s.re g ∂μ ≤ ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * wt Φ s.re g ∂μ ∧
    IntegrableOn (fun g => PartialWhittakerCoefficient (χb K true) 1 φ g * conj (PartialWhittakerCoefficient (χb K true) 1 φ g) * rho Φ s g) DN μ ∧
    EqualRankIntegral₂ μ DP φ (star φ) Φ s = ∫ g in DN, PartialWhittakerCoefficient (χb K true) 1 φ g * conj (PartialWhittakerCoefficient (χb K true) 1 φ g) * rho Φ s g ∂μ := by
  have I := L2.inv K n φ hφ
  have hst : IsSmoothBoundedCuspidal (star φ) := I.2.1
  have wk : PartialWhittakerCoefficient (χb K true)⁻¹ 1 (star φ) = fun g => conj (PartialWhittakerCoefficient (χb K true) 1 φ g) := by
    rw [← L2.χb_not]; funext g; exact (I.2.2.2 true g).2
  have fin2 : ∫⁻ g in DP, ‖(star φ) g‖ₑ ^ 2 * wt Φ s.re g ∂μ ≠ ∞ := by
    simpa only [enorm_star] using hfin
  obtain ⟨h1, h2, h3⟩ := C2.chain K n (χb K true) μ DP DN φ (star φ) (wt Φ s.re) (wt Φ s.re) (rho Φ s) hn
    (L2.ps_χb true) inferInstance hP hN hφ.cont hst.cont (EqualRankIntegral.pInv_of_SC hφ) (EqualRankIntegral.pInv_of_SC hst)
    (Or.inl (C2.mirabolicCuspidal_of_cusp (L2.ps_χb true) hφ.toCu)) (wt_meas hΦ _) (wt_meas hΦ _) (rho_cont hΦ s).measurable
    (wt_P hn Φ _) (wt_P hn Φ _) (rho_P hn Φ s) (wt_N hn Φ _) (wt_N hn Φ _) (rho_N hn Φ s)
    (fun g => by rw [rho_enorm, sq]) hfin fin2
  rw [wk] at h2 h3
  exact ⟨h1, h2, h3⟩

theorem kill {μ₁ : Measure (G1 K (Fin n))} {D₁} [Nonempty (Fin n)] (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) :
    EqualRankIntegral.Kill D₁ μ₁ φ φ' Φ 0 (fun s => s * (s - 1)) (fun s => s / (nd K (Fin n) : ℂ))
      (fun s => (s - 1) / (nd K (Fin n) : ℂ)) := fun s hs => by
  have nd0 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin n)).ne'
  have s0 : s ≠ 0 := by rintro rfl; rcases hs with h | h <;> norm_num at h
  have s1 : s - 1 ≠ 0 := fun e => by
    have : s = 1 := sub_eq_zero.1 e
    subst this; rcases hs with h | h <;> norm_num at h
  simp only [EqualRankIntegral.PolarPart₂, add_zero]
  field_simp

theorem exists_entire_eq_mul_equalRankIntegral (hd : Decay) (hn : 0 < n) {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP : Set (G K n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure] {D₁} (hD₁ : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁)
    {U : Subgroup (GF K n)} {L : ℕ} (hU : IsOpen (U : Set (GF K n))) (hL : 0 < L) {φ : G K n → ℂ}
    {Φ : AdelicRowVector K (Fin n) → ℂ} (d : EqualRankIntegral.Dat U L φ (star φ) Φ 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ s : ℂ, 1 < s.re → H s = s * (s - 1) * EqualRankIntegral₂ μ DP φ (star φ) Φ s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc := fun x y => EqualRankIntegral.exists_entireFamily_constants (D.je hd) μ DP μ₁ D₁ U L x y hn inferInstance hP inferInstance hD₁ hU hL
  obtain ⟨H, Hd, H1, -, -⟩ := EqualRankIntegral.H_ex (μ := μ) (DP := DP) (Q := fun s => s * (s - 1))
    (A₁ := fun s => s / (nd K (Fin n) : ℂ)) (A₀ := fun s => (s - 1) / (nd K (Fin n) : ℂ))
    (by fun_prop) (by fun_prop) (by fun_prop) hc d (kill φ (star φ) Φ)
  exact ⟨H, Hd, H1⟩

theorem dat_of {π : Cusp K (Fin n)} (u : π.Unitary) {φ : G K n → ℂ} (hm : φ ∈ π.1) (hφ : IsSmoothBoundedCuspidal φ)
    {U : Subgroup (GF K n)} (hU : Fix U φ) {L : ℕ} {Φ : AdelicRowVector K (Fin n) → ℂ} (hΦ : RapidDecayWithFourier Φ)
    (hb : ∀ k : ℕ, ∃ A, Bd L k A Φ ∧ Bd L k A (FT Φ)) : EqualRankIntegral.Dat U L φ (star φ) Φ 0 := by
  obtain ⟨s₀, h0, hs⟩ := u
  refine ⟨hφ, hU, (L2.inv K n φ hφ).2.1, hΦ, hb, by simp, fun τ g => ?_⟩
  have e : star (Complex.exp (s₀ * τ)) * Complex.exp (s₀ * τ) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (s₀ * τ) + s₀ * τ = 0 := by
      apply Complex.ext <;> simp [h0]
    rw [this, Complex.exp_zero]
  rw [Pi.star_apply, Pi.star_apply, hs φ hm τ g, zero_mul, Complex.exp_zero, one_mul, star_mul']
  linear_combination (φ g * star (φ g)) * e

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem inf_lr (g : G K n) : inf (lr g) = inf (lr ((g.1, 1) : G K n)) := by
  funext i
  simp only [inf, lr, act, Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.fst_mul]
  rfl

def oneΦ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) : (Fin n → Fv K v) → ℂ := SymplecticTransfer.integralVectorIndicator n v
def ConjWhittakerFamily (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ := conj (W v g)
def c0 (a : ArchimedeanRowVector K (Fin n) → ℂ) (x : ArchimedeanGL₃ K n) : ℂ := a (inf (lr ((x, 1) : G K n)))
def fA (w : ArchimedeanGL₃ K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ℂ) (e : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (x : ArchimedeanGL₃ K n) : ℂ :=
  w x * conj (w x) * (c0 a x * e x) * ((adI x : ℝ) : ℂ) ^ s

theorem admOne : AdmΦ (oneΦ K n) := ⟨fun v => SymplecticTransfer.integralIndicator_mem_schwartzBruhat, Eventually.of_forall fun v => rfl⟩
theorem c0_cont {a : ArchimedeanRowVector K (Fin n) → ℂ} (ha : Continuous a) : Continuous (c0 (n := n) a) :=
  ha.comp ((inf_cont.comp C2.lr_cont).comp (continuous_id.prodMk continuous_const))

theorem le_bar (hn : 0 < n) {π : Cusp K (Fin n)}
    (hl : ∀ v, (π.loc v).Good ∧ SymplecticTransfer.Admis (π.loc v).π ∧ Generic (π.loc v) (ψb true v))
    {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hW : Adm true π W) : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n) := by
  have h1 : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
  have cw : ∀ v, Continuous (W v) := fun v => (LocalIntegrandEulerProduct.GW_psi_of_generic_true (hl v).1 (hl v).2.2).cont (h1 v)
  refine ⟨hn, cw, fun v => Complex.continuous_conj.comp (cw v), fun v => (admOne.1 v).1.continuous,
    fun v u hu g => whittaker_unipotent_mul₅ (h1 v) hu g, fun v u hu g => ?_, hW.2, ?_, Eventually.of_forall fun v => rfl⟩
  · simp only [ConjWhittakerFamily, whittaker_unipotent_mul₅ (h1 v) hu g, map_mul]
    congr 1
    rw [AddChar.inv_apply', Circle.coe_inv_eq_conj]
  · filter_upwards [hW.2] with v hv
    exact ⟨by simp [ConjWhittakerFamily, hv.1], fun k hk g => by simp [ConjWhittakerFamily, hv.2 k hk g]⟩

theorem conj_pW_eq_mul_finprod_conjWhittakerFamily {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hW : AeS W) (w : ArchimedeanGL₃ K n → ℂ) (g : G K n) :
    conj (pW w W g) = conj (w g.1) * ∏ᶠ v, ConjWhittakerFamily W v (cp v g.2) := by
  rw [pW, map_mul]
  congr 1
  exact (starRingEnd ℂ).toMonoidHom.map_finprod (LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hW g.2)

theorem integrand_eq {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n))
    (w : ArchimedeanGL₃ K n → ℂ) (a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (e : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (g : G K n) :
    pW w W g * conj (pW w W g) * (e g.1 * rho (pureTensor₃ a (EqualRankIntegral.PhF (oneΦ K n))) s g) =
      pW (fA w a e s) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s) g := by
  have := D.global_integrand_eq_pureTensor_equalRank w (fun x => conj (w x)) (fun x => c0 a x * e x) s g
  rw [show pW (fA w a e s) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s) g = _ from this.symm, conj_pW_eq_mul_finprod_conjWhittakerFamily D.ae w g]
  simp only [rho, pureTensor₃, c0, ← inf_lr g, pW]
  ring

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def LocalIntegrandOrIndicator (T : Finset (Pl K)) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ :=
  if v ∈ T then EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v g else WhittakerEstimates.unipotentMulIntegralIndicator v g * DetNormPower₂ s v g

variable {T : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem continuous_detNormPower (s : ℂ) (v : Pl K) : Continuous (DetNormPower₂ (K := K) (n := n) s v) := LocalIntegrandEulerProduct.pow_cont v s

theorem continuous_Fo (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n)) (s : ℂ) (v : Pl K) : Continuous (LocalIntegrandOrIndicator T W s v) := by
  unfold LocalIntegrandOrIndicator; split_ifs
  · exact D.continuous_localRankinSelbergIntegrand s v
  · exact (WhittakerEstimates.continuous_unipotentMulIntegralIndicator v).mul (continuous_detNormPower s v)

theorem localFactor_unipotent_mul (s : ℂ) (v : Pl K) {u : GLv (Fin n) v} (hu : SymplecticTransfer.UniT u) (g : GLv (Fin n) v) : DetNormPower₂ s v (u * g) = DetNormPower₂ s v g := by
  simp only [DetNormPower₂, Units.val_mul, Matrix.det_mul, hu.det, one_mul]

theorem Fo_uniT_mul (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n)) (s : ℂ) (v : Pl K) {u : GLv (Fin n) v} (hu : SymplecticTransfer.UniT u)
    (g : GLv (Fin n) v) : LocalIntegrandOrIndicator T W s v (u * g) = LocalIntegrandOrIndicator T W s v g := by
  unfold LocalIntegrandOrIndicator; split_ifs
  · exact D.localRankinSelbergIntegrand_unipotent_mul s v hu g
  · rw [WhittakerEstimates.unipotentMulIntegralIndicator_unipotent_mul v hu, localFactor_unipotent_mul s v hu]

theorem aeS_Fo (s : ℂ) : AeS (LocalIntegrandOrIndicator T W s) := by
  have := (localFactor_aestronglyMeasurable (K := K) (n := n) s)
  filter_upwards [this, (T.finite_toSet.compl_mem_cofinite : (T : Set (Pl K))ᶜ ∈ cofinite)] with v hv hT
  have hT' : v ∉ T := hT
  refine ⟨by simp [LocalIntegrandOrIndicator, hT', WhittakerEstimates.unipotentMulIntegralIndicator_one, hv.1], fun k hk g => ?_⟩
  simp only [LocalIntegrandOrIndicator, hT', if_false, WhittakerEstimates.unipotentMulIntegralIndicator_mul_integral v hk, hv.2 k hk g]

theorem norm_detNormPower (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) : ‖DetNormPower₂ s v g‖ = ‖g.val.det‖ ^ s.re := by
  unfold DetNormPower₂
  exact Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (by simpa using LocalIntegrandEulerProduct.norm_det_ne v g)) s

theorem norm_Fo_le_norm_localRankinSelbergIntegrand (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n)) (s : ℂ) {v : Pl K} (hv : v ∉ T)
    (hW : W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) (g : GLv (Fin n) v) :
    ‖LocalIntegrandOrIndicator T W s v g‖ ≤ ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v g‖ := by
  simp only [LocalIntegrandOrIndicator, hv, if_false]
  by_cases h0 : WhittakerEstimates.unipotentMulIntegralIndicator v g = 0
  · simp [h0]
  obtain ⟨h1, u, k, hu, hk, rfl⟩ := WhittakerEstimates.exists_eq_mul_of_unipotentMulIntegralIndicator_ne_zero v g h0
  rw [h1, one_mul, D.localRankinSelbergIntegrand_unipotent_mul s v hu k, norm_detNormPower, Units.val_mul, Matrix.det_mul, hu.det, one_mul, SymplecticTransfer.norm_det_K hk,
    Real.one_rpow]
  have hWk : W v k = 1 := by rw [← one_mul k, hW.2 k hk, hW.1]
  have hO : oneΦ K n v (SymplecticTransfer.eA n _ ᵥ* k.val) = 1 := by
    simp only [oneΦ, SymplecticTransfer.integralVectorIndicator]
    rw [if_pos]
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [SymplecticTransfer.eA]; split_ifs <;> simp
  simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, hWk, ConjWhittakerFamily, map_one, one_mul, hO, norm_mul, LocalIntegrandEulerProduct.norm_det_ne]
  rw [show ‖((‖k.val.det‖ : ℝ) : ℂ) ^ s‖ = ‖k.val.det‖ ^ s.re from
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (by simpa using LocalIntegrandEulerProduct.norm_det_ne v k)) s,
    SymplecticTransfer.norm_det_K hk, Real.one_rpow]

theorem pW_mul_cpow_eq {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hF : AeS F) (f : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (g : G K n) :
    pW (fun x => f x * ((adI x : ℝ) : ℂ) ^ s) (fun v h => F v h * DetNormPower₂ s v h) g = pW f F g * ((ad g : ℝ) : ℂ) ^ s := by
  rw [pW, pW, LocalIntegrandEulerProduct.ad_cpow, finprod_mul_distrib (finite_mulSupport_cp_of_aeS hF g.2) (finite_mulSupport_cp_of_aeS (localFactor_aestronglyMeasurable s) g.2)]
  ring

theorem localIntegrand_eq_mul_detNormPower (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) : LocalIntegrandOrIndicator T W s v g = LocalIntegrandOrIndicator T W 0 v g * DetNormPower₂ s v g := by
  unfold LocalIntegrandOrIndicator; split_ifs
  · simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, DetNormPower₂, Complex.cpow_zero, mul_one]
  · simp only [DetNormPower₂, Complex.cpow_zero, mul_one]

theorem localRankinSelbergIntegrand_scale (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) :
    EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v g = EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v g * DetNormPower₂ s v g := by
  simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, DetNormPower₂, Complex.cpow_zero, mul_one]

theorem fA_eq_fA_zero_mul_cpow (w : ArchimedeanGL₃ K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ℂ) (e : ArchimedeanGL₃ K n → ℂ) (s : ℂ) (x : ArchimedeanGL₃ K n) :
    fA w a e s x = fA w a e 0 x * ((adI x : ℝ) : ℂ) ^ s := by
  simp only [fA, Complex.cpow_zero, mul_one]

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem integral_pW_eq_mul_of_hasProd {μ : Measure (G K n)} {DN : Set (G K n)} {ν : Measure (ArchimedeanGL₃ K n)} {c : ℝ} (E : IsEulerConstant μ DN ν c)
    {f : ArchimedeanGL₃ K n → ℂ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hfc : Continuous f) (hfN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hFc : ∀ v, Continuous (F v)) (hFN : ∀ v u, SymplecticTransfer.UniT u → ∀ g, F v (u * g) = F v g) (hae : AeS F)
    (hi : IntegrableOn (pW f F) DN μ) {b : ℂ} (hb : HasProd (fun v => intN (F v)) b) :
    ∫ g in DN, pW f F g ∂μ = c * (∫ x, f x ∂ν) * b := by
  by_cases hf0 : f = 0
  · subst hf0; simp [pW]
  by_cases hF0 : ∃ v, F v = 0
  · obtain ⟨v, hv⟩ := hF0
    have hb0 : b = 0 := hb.unique (hasProd_zero_of_exists_eq_zero ⟨v, by simp [hv, intN]⟩)
    simp [LocalIntegrandEulerProduct.pW_eq_zero_of_local_eq_zero hae f hv, hb0]
  · push Not at hF0
    obtain ⟨-, -, a, ha, e⟩ := (E f F hfc hfN hFc hFN hae).1 hi hf0 hF0
    rw [e, ha.unique hb]

theorem integrable_factors_of_integrableOn_pW {μ : Measure (G K n)} {DN : Set (G K n)} {ν : Measure (ArchimedeanGL₃ K n)} {c : ℝ} (E : IsEulerConstant μ DN ν c)
    {f : ArchimedeanGL₃ K n → ℂ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hfc : Continuous f) (hfN : ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hFc : ∀ v, Continuous (F v)) (hFN : ∀ v u, SymplecticTransfer.UniT u → ∀ g, F v (u * g) = F v g) (hae : AeS F)
    (hi : IntegrableOn (pW f F) DN μ) (hf0 : f ≠ 0) (hF0 : ∀ v, F v ≠ 0) :
    Integrable f ν ∧ ∀ v, Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) := by
  obtain ⟨h1, h2, -⟩ := (E f F hfc hfN hFc hFN hae).1 hi hf0 hF0
  exact ⟨h1, h2⟩

def IsNonnegReal (z : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ z = r
theorem IsNonnegReal.mul {z z' : ℂ} (h : IsNonnegReal z) (h' : IsNonnegReal z') : IsNonnegReal (z * z') := by
  obtain ⟨r, r0, rfl⟩ := h; obtain ⟨r', r0', rfl⟩ := h'
  exact ⟨r * r', mul_nonneg r0 r0', by push_cast; ring⟩
theorem IsNonnegReal.one : IsNonnegReal 1 := ⟨1, zero_le_one, by simp⟩
theorem IsNonnegReal.norm {z : ℂ} (h : IsNonnegReal z) : ((‖z‖ : ℝ) : ℂ) = z := by
  obtain ⟨r, r0, rfl⟩ := h; rw [Complex.norm_real, Real.norm_of_nonneg r0]
theorem IsNonnegReal.re {z : ℂ} (h : IsNonnegReal z) : ((z.re : ℝ) : ℂ) = z := by
  obtain ⟨r, r0, rfl⟩ := h; simp
theorem IsNonnegReal.re_nonneg {z : ℂ} (h : IsNonnegReal z) : 0 ≤ z.re := by
  obtain ⟨r, r0, rfl⟩ := h; simpa using r0
theorem isNonnegReal_mul_conj (z : ℂ) : IsNonnegReal (z * conj z) := ⟨Complex.normSq z, Complex.normSq_nonneg z, Complex.mul_conj z⟩
theorem isNonnegReal_finprod {ι : Type*} (f : ι → ℂ) (h : ∀ i, IsNonnegReal (f i)) : IsNonnegReal (∏ᶠ i, f i) :=
  finprod_induction IsNonnegReal IsNonnegReal.one (fun _ _ a b => a.mul b) h
theorem isNonnegReal_pW {f : ArchimedeanGL₃ K n → ℂ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hf : ∀ x, IsNonnegReal (f x)) (hF : ∀ v g, IsNonnegReal (F v g))
    (g : G K n) : IsNonnegReal (pW f F g) := (hf g.1).mul (isNonnegReal_finprod _ fun v => hF v _)

theorem isNonnegReal_onePhi (v : Pl K) (x : Fin n → Fv K v) : IsNonnegReal (oneΦ K n v x) := by
  unfold oneΦ SymplecticTransfer.integralVectorIndicator; split_ifs
  · exact IsNonnegReal.one
  · exact ⟨0, le_rfl, by simp⟩
theorem isNonnegReal_unipotentMulIntegralIndicator (v : Pl K) (g : GLv (Fin n) v) : IsNonnegReal (WhittakerEstimates.unipotentMulIntegralIndicator (n := n) v g) := by
  by_cases h : WhittakerEstimates.unipotentMulIntegralIndicator (n := n) v g = 0
  · exact ⟨0, le_rfl, by simp [h]⟩
  · rw [(WhittakerEstimates.exists_eq_mul_of_unipotentMulIntegralIndicator_ne_zero v g h).1]; exact IsNonnegReal.one
theorem isNonnegReal_Fo_zero (T : Finset (Pl K)) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (v : Pl K) (g : GLv (Fin n) v) :
    IsNonnegReal (LocalIntegrandOrIndicator T W 0 v g) := by
  unfold LocalIntegrandOrIndicator; split_ifs
  · simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, Complex.cpow_zero, mul_one, ConjWhittakerFamily]
    exact (isNonnegReal_mul_conj _).mul (isNonnegReal_onePhi v _)
  · simp only [DetNormPower₂, Complex.cpow_zero, mul_one]; exact isNonnegReal_unipotentMulIntegralIndicator v g
theorem isNonnegReal_localRankinSelbergIntegrand (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (v : Pl K) (g : GLv (Fin n) v) :
    IsNonnegReal (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v g) := by
  simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, Complex.cpow_zero, mul_one, ConjWhittakerFamily]
  exact (isNonnegReal_mul_conj _).mul (isNonnegReal_onePhi v _)
theorem isNonnegReal_fA_zero (w : ArchimedeanGL₃ K n → ℂ) {a : ArchimedeanRowVector K (Fin n) → ℂ} (ha : ∀ y, IsNonnegReal (a y)) (x : ArchimedeanGL₃ K n) : IsNonnegReal (fA w a 1 0 x) := by
  simp only [fA, Pi.one_apply, mul_one, Complex.cpow_zero]
  exact (isNonnegReal_mul_conj _).mul (ha _)

theorem hasProd_intN_Fo (T : Finset (Pl K)) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (s : ℂ) :
    HasProd (fun v => intN (LocalIntegrandOrIndicator T W s v)) (∏ v ∈ T, PsiE (W v) (ConjWhittakerFamily W v) (oneΦ K n v) s) := by
  have h := hasProd_prod_of_ne_finset_one (L := .unconditional (Pl K)) (s := T) (f := fun v => intN (LocalIntegrandOrIndicator T W s v)) fun v hv => by
    have e : LocalIntegrandOrIndicator T W s v = fun g => WhittakerEstimates.unipotentMulIntegralIndicator v g * DetNormPower₂ s v g := funext fun g => by simp [LocalIntegrandOrIndicator, hv]
    simp only [e]; exact WhittakerEstimates.integral_unipotentMulIntegralIndicator v s
  convert h using 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have e : LocalIntegrandOrIndicator T W s v = EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v := funext fun g => by simp [LocalIntegrandOrIndicator, hv]
  simp only [e]; rfl

theorem one_add_sum_le {ι : Type*} (x : ι → ℝ) (h1 : ∀ i, 1 ≤ x i) (s : Finset ι) :
    1 + ∑ i ∈ s, (x i - 1) ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hS : 0 ≤ ∑ i ∈ s, (x i - 1) := Finset.sum_nonneg fun i _ => by linarith [h1 i]
    nlinarith [h1 j]

theorem summable_sub_one {ι : Type*} (x : ι → ℝ) (h1 : ∀ i, 1 ≤ x i) {a : ℂ}
    (hp : HasProd (fun i => (x i : ℂ)) a) : Summable fun i => x i - 1 := by
  have hr : Tendsto (fun s : Finset ι => ∏ i ∈ s, x i) atTop (𝓝 a.re) := by
    have := (Complex.continuous_re.tendsto a).comp hp
    refine this.congr fun s => ?_
    simp [Function.comp, ← Complex.ofReal_prod]
  have bd : ∀ s : Finset ι, ∏ i ∈ s, x i ≤ a.re := fun s => by
    refine ge_of_tendsto hr ((eventually_ge_atTop s).mono fun t hst => ?_)
    rw [← Finset.prod_sdiff hst]
    have p1 : 1 ≤ ∏ i ∈ t \ s, x i := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by linarith [h1 i])).trans
      (one_add_sum_le x h1 _)
    have p0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg fun i _ => by linarith [h1 i]
    nlinarith
  refine summable_of_sum_le (c := a.re - 1) (fun i => by simp only [Pi.zero_apply]; linarith [h1 i]) fun s => ?_
  linarith [one_add_sum_le x h1 s, bd s]

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem norm_finprod {ι : Type*} {f : ι → ℂ} (hf : (Function.mulSupport f).Finite) :
    ‖∏ᶠ i, f i‖ = ∏ᶠ i, ‖f i‖ := by
  rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp),
    finprod_eq_prod_of_mulSupport_subset (fun i => ‖f i‖) (s := hf.toFinset) (fun i hi => ?_), norm_prod]
  simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport] at hi ⊢
  intro e; exact hi (by rw [e, norm_one])

theorem norm_pW_eq_mul_finprod {f : ArchimedeanGL₃ K n → ℂ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hF : AeS F) (g : G K n) :
    ‖pW f F g‖ = ‖f g.1‖ * ∏ᶠ v, ‖F v (cp v g.2)‖ := by
  rw [pW, norm_mul, norm_finprod (finite_mulSupport_cp_of_aeS hF g.2)]

theorem continuous_pW {f : ArchimedeanGL₃ K n → ℂ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (hf : Continuous f) (hF : AeS F)
    (hc : ∀ v, Continuous (F v)) : Continuous (pW f F) := by
  obtain ⟨S, hS⟩ := IntegralFactorisation.of_aeS hF
  exact (hf.comp continuous_fst).mul ((IntegralFactorisation.phi_cont hS hc).comp continuous_snd)

variable {T : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem norm_pW_Fo_le (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n))
    (hsph : ∀ v ∉ T, W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) (f : ArchimedeanGL₃ K n → ℂ) (s : ℂ)
    (g : G K n) : ‖pW f (LocalIntegrandOrIndicator T W s) g‖ ≤ ‖pW f (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s) g‖ := by
  rw [norm_pW_eq_mul_finprod (aeS_Fo s), norm_pW_eq_mul_finprod (D.FF_almostEverywhereSpherical s)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := finite_mulSupport_cp_of_aeS (aeS_Fo (T := T) (W := W) s) g.2
  have h2 := finite_mulSupport_cp_of_aeS (D.FF_almostEverywhereSpherical s) g.2
  set S := (h1.union h2).toFinset
  have s1 : ∀ F : ∀ v : Pl K, GLv (Fin n) v → ℂ, (Function.mulSupport fun v => F v (cp v g.2)) ⊆ S →
      (Function.mulSupport fun v => ‖F v (cp v g.2)‖) ⊆ S := fun F h v hv => h (by
        simp only [Function.mem_mulSupport] at hv ⊢; intro e; exact hv (by rw [e, norm_one]))
  rw [finprod_eq_prod_of_mulSupport_subset _ (s1 _ (by simp [S])),
    finprod_eq_prod_of_mulSupport_subset _ (s1 _ (by simp [S]))]
  refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => ?_
  by_cases hv : v ∈ T
  · simp [LocalIntegrandOrIndicator, hv]
  · exact norm_Fo_le_norm_localRankinSelbergIntegrand D s hv (hsph v hv) _

theorem localRankinSelbergIntegrand_K (hsph : W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) (s : ℂ) {k : GLv (Fin n) v}
    (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v k‖ = 1 := by
  have hWk : W v k = 1 := by rw [← one_mul k, hsph.2 k hk, hsph.1]
  have hO : oneΦ K n v (SymplecticTransfer.eA n _ ᵥ* k.val) = 1 := by
    simp only [oneΦ, SymplecticTransfer.integralVectorIndicator]
    rw [if_pos]
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [SymplecticTransfer.eA]; split_ifs <;> simp
  simp only [EqualRankIntegral.LocalRankinSelbergIntegrand, hWk, ConjWhittakerFamily, map_one, one_mul, hO, norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (by simpa using LocalIntegrandEulerProduct.norm_det_ne v k)) s,
    SymplecticTransfer.norm_det_K hk, Real.one_rpow]

set_option synthInstance.maxHeartbeats 400000 in
theorem one_le_lint (hsph : W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) (s : ℂ)
    (hc : Continuous (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v)) :
    1 ≤ ∫⁻ g, ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v g‖ₑ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lm _ hc.enorm.measurable]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (0 : Fin n → ℤ))
  simp only [SymplecticTransfer.tμ_zero, one_mul]
  rw [show (SymplecticTransfer.δnh v (0 : Fin n → ℤ)) = 1 by simp [SymplecticTransfer.δnh]]
  have e : ∀ k : SymplecticTransfer.IntegralGLSubgroup v (Fin n), ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v k.1‖ₑ = 1 := fun k => by
    rw [← ofReal_norm, localRankinSelbergIntegrand_K hsph s k.2, ENNReal.ofReal_one]
  have _i : IsProbabilityMeasure (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) Set.univ) := SymplecticTransfer.haarN_univ_prob
  simp [e]

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem cpow_ad (g : G K n) (s : ℂ) : ((ad g : ℝ) : ℂ) ^ s = Complex.exp (s * (Real.log (ad g) : ℝ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (RankinSelbergTheory.ad_pos g).ne'), ← Complex.ofReal_log (RankinSelbergTheory.ad_pos g).le,
    mul_comm]

theorem adI_cpow_ne_zero (x : ArchimedeanGL₃ K n) (s : ℂ) : ((adI x : ℝ) : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'))
theorem detNormPower_ne_zero (s : ℂ) (v : Pl K) (g : GLv (Fin n) v) : DetNormPower₂ s v g ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (LocalIntegrandEulerProduct.norm_det_ne v g))

variable {T : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem fA_ne_zero {w : ArchimedeanGL₃ K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ℂ} {e : ArchimedeanGL₃ K n → ℂ} (h : fA w a e 0 ≠ 0) (s : ℂ) :
    fA w a e s ≠ 0 := fun z => h (funext fun x => by
  have := congrFun z x
  rw [fA_eq_fA_zero_mul_cpow] at this
  exact (mul_eq_zero.1 this).resolve_right (adI_cpow_ne_zero x s))

theorem Fo_ne_zero (h : ∀ v, EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v ≠ 0) (s : ℂ) (v : Pl K) : LocalIntegrandOrIndicator T W s v ≠ 0 := by
  intro z
  by_cases hv : v ∈ T
  · refine h v (funext fun g => ?_)
    have := congrFun z g
    simp only [LocalIntegrandOrIndicator, hv, if_true, localRankinSelbergIntegrand_scale s v g] at this
    exact (mul_eq_zero.1 this).resolve_right (detNormPower_ne_zero s v g)
  · have := congrFun z 1
    simp [LocalIntegrandOrIndicator, hv, WhittakerEstimates.unipotentMulIntegralIndicator_one, DetNormPower₂] at this

theorem laplace_pW_fA_Fo_eq_norm_mul_exp (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n)) (w : ArchimedeanGL₃ K n → ℂ) {a : ArchimedeanRowVector K (Fin n) → ℂ}
    (ha : ∀ y, IsNonnegReal (a y)) (s : ℂ) (g : G K n) :
    pW (fA w a 1 s) (LocalIntegrandOrIndicator T W s) g =
      ((‖pW (fA w a 1 0) (LocalIntegrandOrIndicator T W 0) g‖ : ℝ) : ℂ) * Complex.exp (s * (Real.log (ad g) : ℝ)) := by
  have e1 : fA w a 1 s = fun x => fA w a 1 0 x * ((adI x : ℝ) : ℂ) ^ s := funext (fA_eq_fA_zero_mul_cpow w a 1 s)
  have e2 : LocalIntegrandOrIndicator T W s = fun v h => LocalIntegrandOrIndicator T W 0 v h * DetNormPower₂ s v h := funext fun v => funext (localIntegrand_eq_mul_detNormPower s v)
  rw [e1, e2, pW_mul_cpow_eq (aeS_Fo 0), (isNonnegReal_pW (isNonnegReal_fA_zero w ha) (isNonnegReal_Fo_zero T W) g).norm, cpow_ad]

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {T : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem continuous_fA {w : ArchimedeanGL₃ K n → ℂ} (hw : Continuous w) {a : ArchimedeanRowVector K (Fin n) → ℂ} (ha : Continuous a) (s : ℂ) :
    Continuous (fA w a 1 s) := by
  unfold fA
  exact ((hw.mul (Complex.continuous_conj.comp hw)).mul ((c0_cont ha).mul continuous_const)).mul (LocalIntegrandEulerProduct.cpow_cont s)

theorem uniT_jG_inl_of_inN {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : SymplecticTransfer.UniT (jG ((u, 1) : G K n)) := fun a b l =>
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (hu.1 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]))
    (fun w => (hu.2 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]))
    ((SymplecticTransfer.UniT.one a b l).trans (by simp [one_apply, apply_ite Prod.snd]))

theorem fA_mul_of_InN (hn : 0 < n) {w : ArchimedeanGL₃ K n → ℂ} (hN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖w (u * x)‖ = ‖w x‖) (a : ArchimedeanRowVector K (Fin n) → ℂ)
    (s : ℂ) (u : ArchimedeanGL₃ K n) (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ K n) : fA w a 1 s (u * x) = fA w a 1 s x := by
  have e1 : w (u * x) * conj (w (u * x)) = w x * conj (w x) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hN u hu]
  have e2 : c0 a (u * x) = c0 a x := by
    have : ((u * x, 1) : G K n) = (u, 1) * (x, 1) := by simp
    simp only [c0, this, C2.lr_N hn _ (uniT_jG_inl_of_inN hu)]
  simp only [fA, e1, e2, LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent_mul hu, Pi.one_apply]

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {T : Finset (Pl K)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem enorm_ofReal_mul_exp (r σ l : ℝ) (hr : 0 ≤ r) :
    ‖((r : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * (l : ℂ))‖ₑ = ENNReal.ofReal r * ENNReal.ofReal (Real.exp (σ * l)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp,
    ENNReal.ofReal_mul hr]
  congr 2
  simp

theorem landau_step (hn : 0 < n) {μ : Measure (G K n)} {DN : Set (G K n)} (hDN : IsRationalFundamentalDomain 0 μ DN)
    {ν : Measure (ArchimedeanGL₃ K n)} {c : ℝ} (E : IsEulerConstant μ DN ν c) (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n))
    (hsph : ∀ v ∉ T, W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g)
    {w : ArchimedeanGL₃ K n → ℂ} (hw : Continuous w) (hwN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖w (u * x)‖ = ‖w x‖)
    {a : ArchimedeanRowVector K (Fin n) → ℂ} (hac : Continuous a) (ha : ∀ y, IsNonnegReal (a y))
    {H Fx : ℂ → ℂ} (Hd : Differentiable ℂ H) (Fd : Differentiable ℂ Fx) (F1 : Fx 1 ≠ 0)
    (key : ∀ s : ℂ, 1 < s.re → s * (∫ g in DN, pW (fA w a 1 s) (LocalIntegrandOrIndicator T W s) g ∂μ) * Fx s = H s)
    (fin : ∀ σ : ℝ, 1 < σ → ∫⁻ g in DN, ‖pW (fA w a 1 σ) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ) g‖ₑ ∂μ ≠ ⊤)
    (nd1 : fA w a 1 0 ≠ 0) (nd2 : ∀ v, EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 32 ∧ Integrable (fA w a 1 ((1 - 2 * ε : ℝ) : ℂ)) ν ∧
      Integrable (fA w a 1 ((2 + ε : ℝ) : ℂ)) ν := by
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (Fd.continuous.continuousAt.eventually_ne F1)
  set ρ' := min ρ (1 / 2) with hρ'
  have ρ'0 : 0 < ρ' := lt_min ρ0 (by norm_num)
  have ρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have ρ'h : ρ' ≤ 1 / 2 := min_le_right _ _
  set ε := ρ' / 16 with hε
  have ε0 : 0 < ε := by positivity
  set h : G K n → ℂ := pW (fA w a 1 0) (LocalIntegrandOrIndicator T W 0) with hh
  have hc : Continuous h := continuous_pW (continuous_fA hw hac 0) (aeS_Fo 0) (continuous_Fo D 0)
  have hm : Measurable fun g => ‖h g‖₊ := hc.nnnorm.measurable
  set m : Measure (G K n) := (μ.restrict DN).withDensity (fun g => ((‖h g‖₊ : ℝ≥0) : ℝ≥0∞)) with hmd
  set ℓ : G K n → ℝ := fun g => Real.log (ad g) with hℓd
  have hℓ : Measurable ℓ := RankinSelbergTheory.ad_cont.measurable.log
  have lin : ∀ σ : ℝ, ∫⁻ p, ENNReal.ofReal (Real.exp (σ * ℓ p)) ∂m =
      ∫⁻ g in DN, ‖pW (fA w a 1 σ) (LocalIntegrandOrIndicator T W σ) g‖ₑ ∂μ := fun σ => by
    rw [hmd, lintegral_withDensity_eq_lintegral_mul _ hm.coe_nnreal_ennreal
      (by fun_prop : Measurable fun p => ENNReal.ofReal (Real.exp (σ * ℓ p)))]
    refine lintegral_congr fun g => ?_
    rw [laplace_pW_fA_Fo_eq_norm_mul_exp D w ha σ g, enorm_ofReal_mul_exp _ _ _ (norm_nonneg _)]
    have e : ((‖h g‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖h g‖ := by rw [ENNReal.ofReal, norm_toNNReal]
    rw [Pi.mul_apply, e]
  have int : ∀ s : ℂ, ∫ p, Complex.exp (s * ℓ p) ∂m = ∫ g in DN, pW (fA w a 1 s) (LocalIntegrandOrIndicator T W s) g ∂μ := fun s => by
    rw [hmd, integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ‖h g‖₊ • Complex.exp (s * (ℓ g : ℂ)) = _
    rw [laplace_pW_fA_Fo_eq_norm_mul_exp D w ha s g, NNReal.smul_def, Complex.real_smul, coe_nnnorm]
  have finP : ∀ σ : ℝ, 1 < σ → ∫⁻ p, ENNReal.ofReal (Real.exp (σ * ℓ p)) ∂m ≠ ⊤ := fun σ hσ => by
    rw [lin σ]
    exact ne_top_of_le_ne_top (fin σ hσ) (lintegral_mono fun g => by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_pW_Fo_le D hsph _ _ g))
  set Z : ℂ → ℂ := fun s => H s / (s * Fx s)
  have inB : ∀ s : ℂ, dist s 1 < ρ' → s * Fx s ≠ 0 := fun s hs => by
    refine mul_ne_zero (fun z => ?_) (hρ (hs.trans_le ρ'ρ))
    subst z; simp at hs; linarith
  have hZ : DifferentiableOn ℂ Z (Metric.ball (((1 + ε : ℝ)) : ℂ) (4 * ε)) := by
    intro s hs
    have : dist s 1 < ρ' := by
      have h1 : dist s 1 ≤ dist s ((1 + ε : ℝ) : ℂ) + dist ((1 + ε : ℝ) : ℂ) 1 := dist_triangle _ _ _
      have h2 : dist ((1 + ε : ℝ) : ℂ) (1 : ℂ) = ε := by
        rw [Complex.dist_eq]; push_cast; ring_nf; rw [Complex.norm_real, Real.norm_of_nonneg ε0.le]
      have h3 : dist s ((1 + ε : ℝ) : ℂ) < 4 * ε := hs
      linarith
    exact (Hd s).differentiableWithinAt.div ((differentiableAt_id.mul (Fd s)).differentiableWithinAt) (inB s this)
  have he : ∀ᶠ s in 𝓝 (((1 + ε : ℝ)) : ℂ), ∫ p, Complex.exp (s * ℓ p) ∂m = Z s := by
    have U : {s : ℂ | 1 < s.re} ∩ Metric.ball 1 ρ' ∈ 𝓝 (((1 + ε : ℝ)) : ℂ) := by
      refine ((isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball).mem_nhds ⟨?_, ?_⟩
      · simp; linarith
      · rw [Metric.mem_ball, Complex.dist_eq]; push_cast; ring_nf
        rw [Complex.norm_real, Real.norm_of_nonneg ε0.le]; linarith
    filter_upwards [U] with s hs
    rw [int s]
    have k := key s hs.1
    have ne := inB s hs.2
    show _ = H s / (s * Fx s)
    rw [eq_div_iff ne, ← k]; ring
  have L := landauS (m := m) hℓ (a := 1 + ε / 2) (b := 2) (c := 1 + ε) (r := 4 * ε) (by linarith) (by linarith)
    (by linarith) (finP _ (by linarith)) (finP 2 (by norm_num)) hZ he (x := 1 - 2 * ε) (by linarith) (by linarith)
  have intP : ∀ σ : ℝ, ∫⁻ g in DN, ‖pW (fA w a 1 σ) (LocalIntegrandOrIndicator T W σ) g‖ₑ ∂μ ≠ ⊤ →
      Integrable (fA w a 1 σ) ν := fun σ hf => by
    have hi : IntegrableOn (pW (fA w a 1 σ) (LocalIntegrandOrIndicator T W σ)) DN μ :=
      ⟨(continuous_pW (continuous_fA hw hac σ) (aeS_Fo σ) (continuous_Fo D σ)).aestronglyMeasurable, lt_top_iff_ne_top.2 hf⟩
    exact (integrable_factors_of_integrableOn_pW E (continuous_fA hw hac σ) (fA_mul_of_InN hn hwN a σ) (continuous_Fo D σ) (fun v u hu g => Fo_uniT_mul D σ v hu g)
      (aeS_Fo σ) hi (fA_ne_zero nd1 σ) (Fo_ne_zero nd2 σ)).1
  refine ⟨ε, ε0, by linarith, intP _ (by rw [← lin]; exact L), intP _ (by rw [← lin]; exact finP _ (by linarith))⟩

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL RankinSelbergTheory.ZetaIntegralConvergence₂
theorem ennnorm_detNormPower_real {K : Type} [Field K] [NumberField K] {n : ℕ} (σ : ℝ) (v : Pl K) (g : AutomorphicComparison.GLv (Fin n) v) :
    IsNonnegReal (LocalIntegrandEulerProduct.DetNormPower₂ (σ : ℂ) v g) := by
  refine ⟨‖g.val.det‖ ^ σ, Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
  simp only [LocalIntegrandEulerProduct.DetNormPower₂]
  rw [Complex.ofReal_cpow (norm_nonneg _)]
theorem summable_integral_localIntegrand_sub_one {K : Type} [Field K] [NumberField K] {n : ℕ} {W : ∀ v : Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ}
    (D : EqualRankIntegral.EulerProductLocalData LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n)) (T : Finset (Pl K))
    (hsph : ∀ v ∉ T, W v 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) (σ : ℝ)
    (hint : ∀ v, Integrable (EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) {p : ℂ}
    (hp : HasProd (fun v : {v // v ∉ T} => PsiE (W v.1) (ZetaIntegralConvergence₂.ConjWhittakerFamily W v.1) (ZetaIntegralConvergence₂.oneΦ K n v.1) σ) p) :
    Summable fun v => (∫ g, ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) - 1 := by
  set x : Pl K → ℝ := fun v => ∫ g, ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v
  have nr : ∀ v g, IsNonnegReal (EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v g) := fun v g => by
    rw [localRankinSelbergIntegrand_scale]; exact (isNonnegReal_localRankinSelbergIntegrand W v g).mul (ennnorm_detNormPower_real σ v g)
  have ex : ∀ v, PsiE (W v) (ZetaIntegralConvergence₂.ConjWhittakerFamily W v) (ZetaIntegralConvergence₂.oneΦ K n v) σ = (x v : ℂ) := fun v => by
    have e1 : PsiE (W v) (ZetaIntegralConvergence₂.ConjWhittakerFamily W v) (ZetaIntegralConvergence₂.oneΦ K n v) σ = AutomorphicRepresentationsGL.intN (EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v) := rfl
    rw [e1, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ (hint v) (D.continuous_localRankinSelbergIntegrand σ v)]
    show _ = ((∫ g, ‖EqualRankIntegral.LocalRankinSelbergIntegrand W (ZetaIntegralConvergence₂.ConjWhittakerFamily W) (ZetaIntegralConvergence₂.oneΦ K n) σ v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun g => (IsNonnegReal.norm (nr v g)).symm)
  have h1 : ∀ v : {v // v ∉ T}, 1 ≤ x v.1 := fun v => by
    have l := one_le_lint (hsph v.1 v.2) (σ : ℂ) (D.continuous_localRankinSelbergIntegrand σ v.1)
    have fin := (hint v.1).hasFiniteIntegral
    simp only [x]
    rw [integral_norm_eq_lintegral_enorm (hint v.1).aestronglyMeasurable]
    have := ENNReal.toReal_mono fin.ne l
    simpa using this
  have hp' : HasProd (fun v : {v // v ∉ T} => (x v.1 : ℂ)) p := by
    convert hp using 2 with v; exact (ex v.1).symm
  exact (Finset.summable_compl_iff (f := fun v => x v - 1) T).1 (summable_sub_one (fun v : {v // v ∉ T} => x v.1) h1 hp')
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}

theorem norm_unipotent_mul_of_whittakerCoefficient_ne_zero {φ : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {w : ArchimedeanGL₃ K n → ℂ} (hWK : PartialWhittakerCoefficient (χb K true) 1 φ = pW w W)
    {g₀ : G K n} (h0 : PartialWhittakerCoefficient (χb K true) 1 φ g₀ ≠ 0) (u : ArchimedeanGL₃ K n) (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ K n) : ‖w (u * x)‖ = ‖w x‖ := by
  have e := LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul true hφ hu ((x, g₀.2) : G K n)
  rw [hWK] at e h0
  have hP : ∏ᶠ v, W v (cp v g₀.2) ≠ 0 := fun z => h0 (by simp [pW, z])
  have e' : w (u * x) * ∏ᶠ v, W v (cp v g₀.2) = cb true u * w x * ∏ᶠ v, W v (cp v g₀.2) := by
    have : ((u, 1) : G K n) * (x, g₀.2) = (u * x, g₀.2) := by simp
    rw [this] at e; simpa [pW, mul_assoc] using e
  have := mul_right_cancel₀ hP e'
  rw [this, norm_mul, LocalIntegrandEulerProduct.norm_archimedeanCharacter, one_mul]

theorem enorm_adI_cpow (x : ArchimedeanGL₃ K n) (τ : ℝ) : ‖((adI x : ℝ) : ℂ) ^ (τ : ℂ)‖ₑ = ENNReal.ofReal (adI x ^ τ) := by
  rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x)]; simp

theorem target_eq (D : EqualRankIntegral.EulerProductLocalData psi W (ConjWhittakerFamily W) (oneΦ K n)) {φ : G K n → ℂ} {w : ArchimedeanGL₃ K n → ℂ}
    (hWK : PartialWhittakerCoefficient (χb K true) 1 φ = pW w W) (a : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (σ τ : ℝ) (g : G K n) :
    ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖pureTensor₃ a (EqualRankIntegral.PhF (oneΦ K n)) (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) =
      ‖pW (fA w a (fun x => ((adI x : ℝ) : ℂ) ^ (τ : ℂ)) σ) (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) σ) g‖ₑ := by
  rw [← integrand_eq D w a _ σ g, ← hWK, enorm_mul, enorm_mul, enorm_mul, rho_enorm, enorm_adI_cpow]
  have e1 : ‖conj (PartialWhittakerCoefficient (χb K true) 1 φ g)‖ₑ = ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [e1, wt, ENNReal.ofReal_mul (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos g) σ).le, sq]
  simp only [Complex.ofReal_re]
  ring

theorem fA_adI_cpow_eq_fA_add (w : ArchimedeanGL₃ K n → ℂ) (a : ArchimedeanRowVector K (Fin n) → ℂ) (σ τ : ℝ) :
    fA w a (fun x => ((adI x : ℝ) : ℂ) ^ (τ : ℂ)) σ = fA w a 1 ((σ + τ : ℝ) : ℂ) := funext fun x => by
  have h0 : ((adI x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'
  simp only [fA, Pi.one_apply, mul_one]
  rw [show ((σ + τ : ℝ) : ℂ) = (τ : ℂ) + (σ : ℂ) by push_cast; ring, Complex.cpow_add _ _ h0]
  ring

end RankinSelbergTheory.ZetaIntegralConvergence₂
end
end
