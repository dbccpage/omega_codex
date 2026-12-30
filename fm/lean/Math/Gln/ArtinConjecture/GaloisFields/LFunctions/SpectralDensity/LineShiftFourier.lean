import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.MovingLines
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.FourierUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm

variable {m : ℕ}

theorem exp_lin_diff (x : Fin m → ℝ) (q : Fin m → ℂ) (k : Fin m) (z : ℂ) :
    DifferentiableAt ℂ (fun w => exp (∑ a, (x a : ℂ) * Function.update q k w a)) z := by
  refine DifferentiableAt.cexp (DifferentiableAt.fun_sum fun a _ => ?_)
  refine DifferentiableAt.const_mul ?_ _
  by_cases h : a = k
  · subst h; simp only [Function.update_self]; exact differentiableAt_id
  · simp only [Function.update_of_ne h]; exact differentiableAt_const _

theorem box_mul_exp {F : (Fin m → ℂ) → ℂ} {lo hi : Fin m → ℝ} (h : Box F lo hi) (x : Fin m → ℝ) :
    Box (fun v => exp (∑ a, (x a : ℂ) * v a) * F v) lo hi := by
  refine ⟨fun σ hσ hc => ?_, fun q hq k hk => ?_, ?_⟩
  · refine AEStronglyMeasurable.mul ?_ (h.meas σ hσ hc)
    refine Continuous.aestronglyMeasurable ?_
    unfold ln; fun_prop
  · refine DifferentiableAt.fun_mul ?_ (h.diff q hq k hk)
    refine DifferentiableAt.cexp (DifferentiableAt.fun_sum fun a _ => ?_)
    refine DifferentiableAt.const_mul ?_ _
    by_cases h' : a = k
    · subst h'
      refine differentiableAt_id.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [Function.update]
    · refine (differentiableAt_const (q a)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [Function.update, h']
  · obtain ⟨C, hC⟩ := h.bd
    refine ⟨Real.exp (∑ a, |x a| * (|lo a| + |hi a|)) * C, fun σ hσ s => ?_⟩
    rw [norm_mul, Complex.norm_exp, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hC σ hσ s) (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : ((x a : ℂ) * ln σ s a).re = x a * σ a := by simp [ln]
    rw [e]
    have h1 : |σ a| ≤ |lo a| + |hi a| := by
      have := hσ.1 a; have := hσ.2 a
      rw [abs_le]; constructor <;> cases abs_cases (lo a) <;> cases abs_cases (hi a) <;> linarith
    calc x a * σ a ≤ |x a * σ a| := le_abs_self _
      _ = |x a| * |σ a| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem dual_eq (L : StrongDual ℝ (Fin m → ℝ)) (t : Fin m → ℝ) :
    L t = ∑ a, L (Pi.single a 1) * t a := by
  conv_lhs => rw [pi_eq_sum_univ t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

theorem exp_sum_mul_verticalLine (x : Fin m → ℝ) (σ : ℝ) (t : Fin m → ℝ) :
    exp (∑ a, (x a : ℂ) * ln (fun _ => σ) t a) = exp ((σ * ∑ a, x a : ℝ) : ℂ) * exp ((∑ a, x a * t a : ℝ) * I) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [ln, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem integral_mul_density_eq_of_fourier (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (d : (Fin m → ℝ) → ℂ) (hd : Measurable d)
    (hd1 : ∀ t, ‖d t‖ ≤ 1) (M : ℝ) (hM : -1 ≤ M) (P₀ F₀ : (Fin m → ℂ) → ℂ)
    (hP : Box P₀ (fun _ => -2) (fun _ => -1)) (hF : Box F₀ (fun _ => -1) (fun _ => M))
    (hPF : ∀ t, P₀ (ln (fun _ => -1) t) = F₀ (ln (fun _ => -1) t))
    (H₀ ρ : (Fin m → ℝ) → ℂ) (hHc : Continuous H₀) (hH0 : ∀ t, H₀ t ≠ 0) (CH : ℝ) (hHb : ∀ t, ‖H₀ t‖ ≤ CH)
    (hHρ : ∀ᵐ t, H₀ t * ρ t = F₀ (ln (fun _ => M) t))
    (heq : ∀ x : Fin m → ℝ, ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => M) t a) * H₀ t * d t ∂ν =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => -2) t a) * P₀ (ln (fun _ => -2) t))
    (F : (Fin m → ℝ) → ℂ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∫ t, F t * d t ∂ν = ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, F t * ρ t := by
  set κ : ℂ := ((2 * Real.pi : ℂ) ^ m)⁻¹ with hκ
  have shift : ∀ x : Fin m → ℝ, ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => -2) t a) * P₀ (ln (fun _ => -2) t) =
      ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => M) t a) * F₀ (ln (fun _ => M) t) := by
    intro x
    have s1 := (box_mul_exp hP x).shift (fun _ => by norm_num)
    have s2 := (box_mul_exp hF x).shift (fun _ => hM)
    rw [s1, ← s2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show _ * P₀ _ = _ * F₀ _
    rw [hPF t]
  have hψi : Integrable (fun t => F₀ (ln (fun _ => M) t)) :=
    hF.intble (σ := fun _ => M) ⟨fun _ => hM, le_refl _⟩ (fun _ => Or.inr rfl)
  set ψ₁ : (Fin m → ℝ) → ℂ := hψi.1.mk _ with hψ₁
  have hψ₁m : Measurable ψ₁ := hψi.1.stronglyMeasurable_mk.measurable
  have hψ₁e : (fun t => F₀ (ln (fun _ => M) t)) =ᵐ[volume] ψ₁ := hψi.1.ae_eq_mk
  have hψ₁i : Integrable ψ₁ := hψi.congr hψ₁e
  have hψ₂i : Integrable (fun t => κ * ψ₁ t) := hψ₁i.const_mul κ
  have hFT : ∀ L : StrongDual ℝ (Fin m → ℝ), ∫ t, exp (L t * I) * (H₀ t * d t) ∂ν =
      ∫ t, exp (L t * I) * (κ * ψ₁ t) := by
    intro L
    set x : Fin m → ℝ := fun a => L (Pi.single a 1)
    have e1 := heq x
    rw [shift x] at e1
    have hE : exp ((M * ∑ a, x a : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hL : ∀ t, exp ((L t : ℂ) * I) = exp ((∑ a, x a * t a : ℝ) * I) := fun t => by rw [dual_eq L t]
    simp only [exp_sum_mul_verticalLine x M] at e1
    have l1 : ∫ t, exp ((M * ∑ a, x a : ℝ) : ℂ) * exp ((∑ a, x a * t a : ℝ) * I) * H₀ t * d t ∂ν =
        exp ((M * ∑ a, x a : ℝ) : ℂ) * ∫ t, exp (L t * I) * (H₀ t * d t) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hL t]; ring
    have l2 : ∫ t, exp ((M * ∑ a, x a : ℝ) : ℂ) * exp ((∑ a, x a * t a : ℝ) * I) * F₀ (ln (fun _ => M) t) =
        exp ((M * ∑ a, x a : ℝ) : ℂ) * ∫ t, exp (L t * I) * ψ₁ t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hψ₁e.mono fun t ht => ?_)
      simp only [hL t, ← ht]; ring
    rw [l1, l2] at e1
    have e2 : ∫ t, exp (L t * I) * (κ * ψ₁ t) = κ * ∫ t, exp (L t * I) * ψ₁ t := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t => ?_); simp only; ring
    rw [e2]
    have e3 : exp ((M * ∑ a, x a : ℝ) : ℂ) * ∫ t, exp (L t * I) * (H₀ t * d t) ∂ν =
        exp ((M * ∑ a, x a : ℝ) : ℂ) * (κ * ∫ t, exp (L t * I) * ψ₁ t) := by rw [e1]; ring
    exact mul_left_cancel₀ hE e3
  set G : (Fin m → ℝ) → ℂ := fun t => F t / H₀ t
  have hGc : Continuous G := hFc.div hHc hH0
  have hGs : HasCompactSupport G := by
    have : G = fun t => F t * (H₀ t)⁻¹ := by funext t; simp [G, div_eq_mul_inv]
    rw [this]; exact hFs.mul_right
  obtain ⟨CG, hCG⟩ := hGc.bounded_above_of_compact_support hGs
  have hφm : Measurable fun t => H₀ t * d t := hHc.measurable.mul hd
  have hφb : ∀ t, ‖H₀ t * d t‖ ≤ CH := fun t => by
    rw [norm_mul]; nlinarith [hd1 t, norm_nonneg (H₀ t), norm_nonneg (d t), hHb t]
  have key := four_eq ν volume (fun t => H₀ t * d t) (fun t => κ * ψ₁ t) hφm CH hφb
    (measurable_const.mul hψ₁m) hψ₂i hFT G hGc.measurable CG hCG
  have k1 : ∫ t, G t * (H₀ t * d t) ∂ν = ∫ t, F t * d t ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [G]; field_simp [hH0 t]
  have k2 : ∫ t, G t * (κ * ψ₁ t) = κ * ∫ t, F t * ρ t := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((hψ₁e.and hHρ).mono fun t ht => ?_)
    simp only [G]
    rw [← show F₀ (ln (fun _ => M) t) = ψ₁ t from ht.1, ← ht.2]
    field_simp [hH0 t]
  rw [← k1, key, k2]

end ArtinGaloisProofs.a12_s4
