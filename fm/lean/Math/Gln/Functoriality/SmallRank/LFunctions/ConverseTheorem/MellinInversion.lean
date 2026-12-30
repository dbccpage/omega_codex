import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
section
open Complex MeasureTheory Filter
noncomputable section
namespace UnitaryConverseTheorem.Cp.GaussianMellinInversion
def gk (c w : ℂ) : ℂ := cexp (w ^ 2 / 4 - w * c)
def GaussianIntegralConst : ℂ := ((Real.pi : ℂ) / -(-1 / 4)) ^ (1 / 2 : ℂ)
theorem Gc_ne : GaussianIntegralConst ≠ 0 := by
  unfold GaussianIntegralConst
  rw [Ne, cpow_eq_zero_iff]
  have := Real.pi_ne_zero
  simp [this]
theorem quad_eq (σ t : ℝ) (u : ℂ) : ((σ : ℂ) + t * I) ^ 2 / 4 + ((σ : ℂ) + t * I) * u =
    (-1 / 4 : ℂ) * (t : ℂ) ^ 2 + (I * (σ / 2 + u)) * t + (σ ^ 2 / 4 + σ * u) := by
  have := I_sq
  linear_combination ((t : ℂ) ^ 2 / 4) * this
theorem gauss (σ : ℝ) (u : ℂ) :
    ∫ t : ℝ, cexp (((σ : ℂ) + t * I) ^ 2 / 4 + ((σ : ℂ) + t * I) * u) = GaussianIntegralConst * cexp (-u ^ 2) := by
  have h : ((-1 / 4 : ℂ)).re < 0 := by norm_num
  simp_rw [quad_eq]
  rw [integral_cexp_quadratic h, GaussianIntegralConst]
  congr 2
  have := I_sq
  linear_combination ((σ / 2 + u : ℂ) ^ 2) * this
theorem gauss_int (σ : ℝ) (u : ℂ) :
    Integrable fun t : ℝ => cexp (((σ : ℂ) + t * I) ^ 2 / 4 + ((σ : ℂ) + t * I) * u) := by
  have h : ((-1 / 4 : ℂ)).re < 0 := by norm_num
  simp_rw [quad_eq]
  exact integrable_cexp_quadratic' h _ _
theorem integrable_gk_vertical (c : ℂ) (σ : ℝ) : Integrable fun t : ℝ => gk c ((σ : ℂ) + t * I) := by
  have := gauss_int σ (-c)
  refine this.congr (.of_forall fun t => ?_)
  simp only [gk]
  congr 1
  ring
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
theorem fubini_integral_integral_swap_bounded_kernel {f : X → ℂ} (hf : Integrable f μ) {g : ℝ → ℂ} (hg : Integrable g) {k : X → ℝ → ℂ}
    (hk : Measurable (Function.uncurry k)) (hb : ∀ x t, ‖k x t‖ ≤ 1) :
    ∫ x, f x * (∫ t, g t * k x t) ∂μ = ∫ t, g t * ∫ x, f x * k x t ∂μ := by
  have hs := hf.aefinStronglyMeasurable
  have hT := hs.measurableSet
  have := hs.sigmaFinite_restrict
  have h0 := hs.ae_eq_zero_compl
  rw [EventuallyEq, ae_restrict_iff' hT.compl] at h0
  have red : ∀ Φ : X → ℂ, ∫ x, f x * Φ x ∂μ = ∫ x in hs.sigmaFiniteSet, f x * Φ x ∂μ := fun Φ => by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [h0] with x hx hxT
    simp [hx hxT]
  have hH : Integrable (fun p : X × ℝ => (f p.1 * g p.2) * k p.1 p.2)
      ((μ.restrict hs.sigmaFiniteSet).prod volume) :=
    (hf.restrict.mul_prod hg).mul_bdd (c := 1) hk.aestronglyMeasurable (.of_forall fun p => hb _ _)
  rw [red]
  simp_rw [red fun x => k x _]
  calc _ = ∫ x in hs.sigmaFiniteSet, (∫ t, f x * g t * k x t) ∂μ := by
        simp_rw [← integral_const_mul, mul_assoc]
    _ = ∫ t, ∫ x in hs.sigmaFiniteSet, f x * g t * k x t ∂μ := integral_integral_swap hH
    _ = _ := by
        congr 1; ext t
        rw [← integral_const_mul]
        congr 1; ext x; ring
theorem line {a : X → ℂ} {τ : X → ℝ} (hτ : Measurable τ) {σ : ℝ} {J : ℂ → ℂ} (c : ℂ)
    (h : ∀ t : ℝ, Integrable (fun x => a x * cexp (((σ : ℂ) + t * I) * τ x)) μ ∧
      J ((σ : ℂ) + t * I) = ∫ x, a x * cexp (((σ : ℂ) + t * I) * τ x) ∂μ) :
    GaussianIntegralConst * ∫ x, a x * cexp (-((τ x : ℂ) - c) ^ 2) ∂μ = ∫ t : ℝ, gk c ((σ : ℂ) + t * I) * J ((σ : ℂ) + t * I) := by
  have hf : Integrable (fun x => a x * cexp (σ * τ x)) μ := by simpa using (h 0).1
  have hk : Measurable (Function.uncurry fun (x : X) (t : ℝ) => cexp (t * I * τ x)) := by
    have : Measurable fun p : X × ℝ => τ p.1 := hτ.comp measurable_fst
    unfold Function.uncurry
    fun_prop
  have hb : ∀ (x : X) (t : ℝ), ‖cexp (t * I * τ x)‖ ≤ 1 := fun x t => by
    have : (t * I * τ x : ℂ) = ((t * τ x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have := fubini_integral_integral_swap_bounded_kernel hf (integrable_gk_vertical c σ) hk hb
  rw [← integral_const_mul]
  have e1 : ∀ x, GaussianIntegralConst * (a x * cexp (-((τ x : ℂ) - c) ^ 2)) =
      a x * cexp (σ * τ x) * ∫ t : ℝ, gk c ((σ : ℂ) + t * I) * cexp (t * I * τ x) := fun x => by
    have h2 := gauss σ ((τ x : ℂ) - c)
    have h3 : ∀ t : ℝ, cexp (((σ : ℂ) + t * I) ^ 2 / 4 + ((σ : ℂ) + t * I) * ((τ x : ℂ) - c)) =
        cexp (σ * τ x) * (gk c ((σ : ℂ) + t * I) * cexp (t * I * τ x)) := fun t => by
      simp only [gk, ← Complex.exp_add]
      congr 1
      ring
    simp_rw [h3] at h2
    rw [integral_const_mul] at h2
    rw [mul_assoc (a x), h2]
    ring
  simp_rw [e1]
  rw [this]
  congr 1; ext t
  rw [(h t).2]
  congr 2; ext x
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring
theorem gk_rapid_decay_on_strip (c : ℂ) (a b : ℝ) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖gk c s‖ * (1 + |s.im|) ^ N ≤ K := by
  set B := |a| + |b|
  refine ⟨N.factorial * Real.exp (1 + B ^ 2 / 4 + B * |c.re| + (|c.im| + 1) ^ 2), by positivity, fun s h1 h2 => ?_⟩
  have hB : |s.re| ≤ B := by
    have := abs_nonneg a; have := abs_nonneg b
    rw [abs_le]; constructor
    · have := neg_abs_le a; linarith
    · have := le_abs_self b; linarith
  have hp : (1 + |s.im|) ^ N ≤ N.factorial * Real.exp (1 + |s.im|) := by
    have := Real.pow_div_factorial_le_exp (1 + |s.im|) (by positivity) N
    rwa [div_le_iff₀' (by positivity)] at this
  have hn : ‖gk c s‖ = Real.exp (((s.re ^ 2 - s.im ^ 2) / 4) - (s.re * c.re - s.im * c.im)) := by
    rw [gk, norm_exp]
    congr 1
    simp [pow_two]
  rw [hn]
  calc _ ≤ Real.exp (((s.re ^ 2 - s.im ^ 2) / 4) - (s.re * c.re - s.im * c.im)) * (N.factorial * Real.exp (1 + |s.im|)) := by gcongr
    _ = N.factorial * Real.exp (((s.re ^ 2 - s.im ^ 2) / 4) - (s.re * c.re - s.im * c.im) + (1 + |s.im|)) := by
        rw [Real.exp_add _ (1 + |s.im|)]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have e1 : s.re ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; gcongr
        have e2 : -(s.re * c.re) ≤ B * |c.re| := by
          have : |s.re * c.re| ≤ B * |c.re| := by rw [abs_mul]; gcongr
          have := neg_abs_le (s.re * c.re)
          linarith
        have e3 : s.im * c.im ≤ |s.im| * |c.im| := by rw [← abs_mul]; exact le_abs_self _
        have e4 := sq_abs s.im
        nlinarith [sq_nonneg (|s.im| / 2 - (|c.im| + 1))]
theorem strip {J : ℂ → ℂ} (hJ : Differentiable ℂ J)
    (hP : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖J s‖ ≤ C * (1 + |s.im|) ^ N)
    (c : ℂ) (a b : ℝ) : ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (fun w => gk c w * J w) a b K := by
  obtain ⟨C, N, hC⟩ := hP a b
  obtain ⟨K, hK, hb⟩ := gk_rapid_decay_on_strip c a b (N + 2)
  have hd : Differentiable ℂ fun w => gk c w * J w := by
    have : Differentiable ℂ (gk c) := by unfold gk; fun_prop
    exact this.mul hJ
  refine ⟨|C| * K, hd.continuous.continuousOn, hd.differentiableOn, fun s h1 h2 => ?_⟩
  have h3 := hC s h1 h2
  have h4 := hb s h1 h2
  have h0 : (0 : ℝ) < 1 + |s.im| := by positivity
  calc ‖gk c s * J s‖ * (1 + |s.im|) ^ 2 = ‖J s‖ * (‖gk c s‖ * (1 + |s.im|) ^ 2) := by rw [norm_mul]; ring
    _ ≤ (|C| * (1 + |s.im|) ^ N) * (‖gk c s‖ * (1 + |s.im|) ^ 2) := by
        gcongr
        exact h3.trans (by gcongr; exact le_abs_self C)
    _ = |C| * (‖gk c s‖ * (1 + |s.im|) ^ (N + 2)) := by ring
    _ ≤ _ := by gcongr
end UnitaryConverseTheorem.Cp.GaussianMellinInversion
end
end
section
open Complex MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
namespace UnitaryConverseTheorem.Cp.GaussianMellinInversion
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ}
def nu (μ : Measure X) (p : X → ℝ) (u : X → ℝ) := (μ.withDensity fun y => ENNReal.ofReal (u y)).map p
theorem nu_int (hp : Measurable p) {u : X → ℝ} (hu : Integrable u μ) {φ : ℝ → ℂ} (hφ : Measurable φ) :
    ∫ x, φ x ∂nu μ p u = ∫ y, (max (u y) 0 : ℝ) * φ (p y) ∂μ := by
  rw [nu, integral_map hp.aemeasurable hφ.aestronglyMeasurable]
  exact integral_withDensity_eq_integral_smul₀ hu.1.aemeasurable.real_toNNReal _
theorem nu_sub (hp : Measurable p) {u : X → ℝ} (hu : Integrable u μ) {φ : ℝ → ℂ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ y, u y * φ (p y) ∂μ = ∫ x, φ x ∂nu μ p u - ∫ x, φ x ∂nu μ p (-u) := by
  have hb : ∀ w : X → ℝ, Integrable w μ → Integrable (fun y => (max (w y) 0 : ℝ) * φ (p y)) μ := fun w hw =>
    hw.pos_part.ofReal.mul_bdd (hφ.comp hp).aestronglyMeasurable (.of_forall fun y => hC _)
  rw [nu_int hp hu hφ, nu_int hp hu.neg hφ, ← integral_sub (hb _ hu) (hb _ hu.neg)]
  congr 1; ext y
  rw [← sub_mul, ← Complex.ofReal_sub, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
theorem real_case (hp : Measurable p) {u : X → ℝ} (hu : Integrable u μ)
    (h : ∀ y : ℝ, ∫ x, u x * cexp (y * p x * I) ∂μ = 0)
    {φ : ℝ → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : ∫ y, u y * φ (p y) ∂μ = 0 := by
  have fin : ∀ w : X → ℝ, Integrable w μ → IsFiniteMeasure (nu μ p w) := fun w hw => by
    have := isFiniteMeasure_withDensity_ofReal hw.2
    unfold nu; infer_instance
  have := fin _ hu; have := fin _ hu.neg
  have e : nu μ p u = nu μ p (-u) := Measure.ext_of_charFun (funext fun y => by
    rw [charFun_apply_real, charFun_apply_real, ← sub_eq_zero,
      ← nu_sub hp hu (φ := fun x => cexp (y * x * I)) (C := 1) (by fun_prop)
        (fun x => by rw [← Complex.ofReal_mul]; exact (norm_exp_ofReal_mul_I _).le), h])
  rw [nu_sub hp hu hφ hC, ← e, sub_self]
theorem cplx_case (hp : Measurable p) {f : X → ℂ} (hf : Integrable f μ)
    (h : ∀ y : ℝ, ∫ x, f x * cexp (y * p x * I) ∂μ = 0)
    {φ : ℝ → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) : ∫ x, f x * φ (p x) ∂μ = 0 := by
  have hE : ∀ (y : ℝ) (g : X → ℂ), Integrable g μ → Integrable (fun x => g x * cexp (y * p x * I)) μ := fun y g hg =>
    hg.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun x => by rw [← Complex.ofReal_mul]; exact (norm_exp_ofReal_mul_I _).le)
  have hcj : Integrable (fun x => conj (f x)) μ :=
    hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1) (.of_forall fun x => by simp)
  have hc : ∀ y : ℝ, ∫ x, conj (f x) * cexp (y * p x * I) ∂μ = 0 := fun y => by
    have := congrArg conj (h (-y))
    rw [← integral_conj, map_zero] at this
    rw [← this]
    congr 1; ext x
    rw [map_mul, ← exp_conj]
    congr 2
    simp [conj_ofReal]
  have hre : ∀ y : ℝ, ∫ x, ((f x).re : ℂ) * cexp (y * p x * I) ∂μ = 0 := fun y => by
    have e : ∀ x, ((f x).re : ℂ) * cexp (y * p x * I) =
        (1 / 2) * (f x * cexp (y * p x * I) + conj (f x) * cexp (y * p x * I)) := fun x => by
      have := add_conj (f x)
      push_cast at this
      linear_combination (-cexp (y * p x * I) / 2) * this
    simp_rw [e]
    rw [integral_const_mul, integral_add (hE y _ hf) (hE y _ hcj), h, hc]
    simp
  have him : ∀ y : ℝ, ∫ x, ((f x).im : ℂ) * cexp (y * p x * I) ∂μ = 0 := fun y => by
    have e : ∀ x, ((f x).im : ℂ) * cexp (y * p x * I) =
        (-I / 2) * (f x * cexp (y * p x * I) - conj (f x) * cexp (y * p x * I)) := fun x => by
      have := sub_conj (f x)
      push_cast at this
      linear_combination (I / 2 * cexp (y * p x * I)) * this + ((f x).im * cexp (y * p x * I)) * I_sq
    simp_rw [e]
    rw [integral_const_mul, integral_sub (hE y _ hf) (hE y _ hcj), h, hc]
    simp
  have hR : Integrable (fun x => (f x).re) μ := hf.re
  have hI : Integrable (fun x => (f x).im) μ := hf.im
  have r1 := real_case hp hR hre hφ hC
  have r2 := real_case hp hI him hφ hC
  have hb : ∀ w : X → ℝ, Integrable w μ → Integrable (fun y => (w y : ℂ) * φ (p y)) μ := fun w hw =>
    hw.ofReal.mul_bdd (hφ.comp hp).aestronglyMeasurable (.of_forall fun y => hC _)
  have e : ∀ x, f x * φ (p x) = ((f x).re : ℂ) * φ (p x) + I * (((f x).im : ℂ) * φ (p x)) := fun x => by
    conv_lhs => rw [← re_add_im (f x)]
    ring
  simp_rw [e]
  rw [integral_add (hb _ hR) ((hb _ hI).const_mul _), integral_const_mul, r1, r2]
  simp
theorem gint {f : X → ℂ} {τ : X → ℝ} (hτ : Measurable τ) {σ : ℝ}
    (hf : Integrable (fun x => f x * cexp (σ * τ x)) μ) (c : ℂ) :
    Integrable (fun x => f x * cexp (-((τ x : ℂ) - c) ^ 2)) μ := by
  have h := hf.mul_bdd (g := fun x => cexp (-((τ x : ℂ) - c) ^ 2 - σ * τ x))
    (c := Real.exp (c.im ^ 2 + σ ^ 2 / 4 - σ * c.re)) (by fun_prop) (.of_forall fun x => by
      rw [norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have : (-((τ x : ℂ) - c) ^ 2 - σ * τ x).re = -(τ x - c.re) ^ 2 + c.im ^ 2 - σ * τ x := by
        simp [pow_two]
        ring
      rw [this]
      nlinarith [sq_nonneg (τ x - c.re + σ / 2)])
  refine h.congr (.of_forall fun x => ?_)
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  ring
theorem core {a b : X → ℂ} {τ : X → ℝ} (hτ : Measurable τ) {J : ℂ → ℂ} (hJ : Differentiable ℂ J)
    (hP : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖J s‖ ≤ C * (1 + |s.im|) ^ N)
    {σ₁ σ₂ : ℝ} (h12 : σ₁ ≤ σ₂)
    (ha : ∀ t : ℝ, Integrable (fun x => a x * cexp (((σ₂ : ℂ) + t * I) * τ x)) μ ∧
      J ((σ₂ : ℂ) + t * I) = ∫ x, a x * cexp (((σ₂ : ℂ) + t * I) * τ x) ∂μ)
    (hb : ∀ t : ℝ, Integrable (fun x => b x * cexp (((σ₁ : ℂ) + t * I) * τ x)) μ ∧
      J ((σ₁ : ℂ) + t * I) = ∫ x, b x * cexp (((σ₁ : ℂ) + t * I) * τ x) ∂μ)
    (θ : ℝ → ℂ) (hθ : Continuous θ) (hc : HasCompactSupport θ) :
    Integrable (fun x => (a x - b x) * θ (τ x)) μ ∧ ∫ x, (a x - b x) * θ (τ x) ∂μ = 0 := by
  have hfa : Integrable (fun x => a x * cexp (σ₂ * τ x)) μ := by simpa using (ha 0).1
  have hfb : Integrable (fun x => b x * cexp (σ₁ * τ x)) μ := by simpa using (hb 0).1
  have ia := gint hτ hfa
  have ib := gint hτ hfb
  have heq : ∀ c, ∫ x, a x * cexp (-((τ x : ℂ) - c) ^ 2) ∂μ = ∫ x, b x * cexp (-((τ x : ℂ) - c) ^ 2) ∂μ := fun c => by
    obtain ⟨K, hK⟩ := strip hJ hP c σ₁ σ₂
    have := hK.shift h12
    rw [← line hτ c hb, ← line hτ c ha] at this
    exact (mul_left_cancel₀ Gc_ne this).symm
  set f : X → ℂ := fun x => (a x - b x) * cexp (-((τ x : ℂ) - 0) ^ 2) with hf
  have fi : Integrable f μ := by
    have := (ia 0).sub (ib 0)
    refine this.congr (.of_forall fun x => ?_)
    simp only [hf, Pi.sub_apply]
    ring
  have h0 : ∀ y : ℝ, ∫ x, f x * cexp (y * τ x * I) ∂μ = 0 := fun y => by
    have e : ∀ x, f x * cexp (y * τ x * I) = cexp (-(y : ℂ) ^ 2 / 4) *
        (a x * cexp (-((τ x : ℂ) - y * I / 2) ^ 2) - b x * cexp (-((τ x : ℂ) - y * I / 2) ^ 2)) := fun x => by
      have e1 : cexp (-((τ x : ℂ) - 0) ^ 2) * cexp (y * τ x * I) =
          cexp (-(y : ℂ) ^ 2 / 4) * cexp (-((τ x : ℂ) - y * I / 2) ^ 2) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have := I_sq
        linear_combination ((y : ℂ) ^ 2 / 4) * this
      simp only [hf]
      rw [mul_assoc, e1]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub (ia _) (ib _), heq, sub_self, mul_zero]
  set φ : ℝ → ℂ := fun t => θ t * cexp ((t : ℂ) ^ 2) with hφ
  have φc : Continuous φ := by fun_prop
  have φs : HasCompactSupport φ := hc.mul_right
  obtain ⟨C, hC⟩ := φs.exists_bound_of_continuous φc
  have e : ∀ x, (a x - b x) * θ (τ x) = f x * φ (τ x) := fun x => by
    have : cexp (-((τ x : ℂ) - 0) ^ 2) * cexp ((τ x : ℂ) ^ 2) = 1 := by
      rw [← Complex.exp_add]
      simp
    simp only [hf, hφ]
    linear_combination (-(a x - b x) * θ (τ x)) * this
  simp_rw [e]
  exact ⟨fi.mul_bdd ((φc.measurable.comp hτ).aestronglyMeasurable) (.of_forall fun x => hC _),
    cplx_case hτ fi h0 φc.measurable hC⟩
end UnitaryConverseTheorem.Cp.GaussianMellinInversion
end
end
section
open Complex MeasureTheory
noncomputable section
namespace UnitaryConverseTheorem.Cp
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem mellinInversion_holds : MellinInversion := by
  intro X _ μ a b d I x₀ hd hpos hI hP ha hb θ hθ hc
  have e : ∀ (x : X) (w : ℂ), ((d x : ℝ) : ℂ) ^ (w + 1 / 2 - 1 / 2) = cexp (w * (Real.log (d x) : ℝ)) := fun x w => by
    rw [add_sub_cancel_right, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hpos x).ne'),
      Complex.ofReal_log (hpos x).le, mul_comm]
  have hJ : Differentiable ℂ fun w : ℂ => I (w + 1 / 2) := hI.comp (differentiable_id.add_const _)
  have hPJ : ∀ a' b' : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a' ≤ s.re → s.re ≤ b' →
      ‖I (s + 1 / 2)‖ ≤ C * (1 + |s.im|) ^ N := fun a' b' => by
    obtain ⟨C, N, h⟩ := hP (a' + 1 / 2) (b' + 1 / 2)
    refine ⟨C, N, fun s h1 h2 => ?_⟩
    have r : (s + 1 / 2 : ℂ).re = s.re + 1 / 2 := by simp
    have i : (s + 1 / 2 : ℂ).im = s.im := by simp
    have := h (s + 1 / 2) (by rw [r]; linarith) (by rw [r]; linarith)
    rwa [i] at this
  have h1 := le_abs_self x₀
  have h2 := neg_abs_le x₀
  have h3 := abs_nonneg x₀
  refine GaussianMellinInversion.core (μ := μ) (a := a) (b := b) (τ := fun x => Real.log (d x)) hd.log hJ hPJ
    (σ₁ := -|x₀| - 2) (σ₂ := |x₀| + 1) (by linarith) (fun t => ?_) (fun t => ?_) θ hθ hc
  · have r : x₀ < (((|x₀| + 1 : ℝ) : ℂ) + t * Complex.I + 1 / 2 : ℂ).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      norm_num
      linarith
    have := ha _ r
    simp only [e] at this
    exact this
  · have r : (((-|x₀| - 2 : ℝ) : ℂ) + t * Complex.I + 1 / 2 : ℂ).re < -x₀ := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      norm_num
      linarith
    have := hb _ r
    simp only [e] at this
    exact this
theorem converseTheorem_of_local_data (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) (h1 : ExistsRamifiedLocalData) (h2 : LocalWhittakerFamilyProperties) (h3 : ClassE) (h4 : Aut) : TotallyRealFunctoriality.ConverseTheoremSupercuspidalTwists := by
  intro k _ n S t φ ω 𝒲 x₀ hn hne uh loc fam nice
  let D : Dat k n := ⟨S, t, φ, ω, 𝒲, x₀, hn, hne, uh, loc, fam, nice⟩
  have L : D.L := fun u => (h1 hS k n (by omega) hn u (D.t u) (lch D.ω u) (D.f u) (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar _ _)).some
  obtain ⟨Ψ, hΨ⟩ := h4 I k n D L
  have hP := (h2 I k n D).1
  obtain ⟨l, ρ, R, H, hH⟩ := UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.tSpec k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP Ψ hΨ
  obtain ⟨z, hz⟩ := UnitaryConverseTheorem.heckeRelationsLocalMaps k S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) hP l ρ R H hH
  exact h3 I k n D ⟨l, ρ, z, fun i => ⟨0, rfl, R.cen i⟩, hz⟩
end UnitaryConverseTheorem.Cp
end
end
