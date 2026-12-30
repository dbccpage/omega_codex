import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.Interpolation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.KernelIntegrability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem leib {E Mf Y : ℂ → ℂ} (hE : Differentiable ℂ E) (hM : Differentiable ℂ Mf) (hY : Differentiable ℂ Y) (Y0 : ∀ s, Y s ≠ 0) (σ : ℝ)
    (h : ∀ s : ℂ, σ < s.re → Mf s = Y s * E s) (m : ℕ) (s₀ : ℂ) :
    iteratedDeriv m E s₀ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * iteratedDeriv i (fun s => (Y s)⁻¹) s₀ * iteratedDeriv (m - i) Mf s₀ := by
  have e : Mf = fun s => Y s * E s := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := ((σ + 1 : ℝ) : ℂ)) (fun s _ => hM.analyticAt s) (fun s _ => (hY.mul hE).analyticAt s) ?_
    have : {s : ℂ | σ < s.re} ∈ 𝓝 ((σ + 1 : ℝ) : ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    exact Filter.mem_of_superset this fun s hs => h s hs
  have hI : Differentiable ℂ fun s => (Y s)⁻¹ := fun s => (hY s).inv (Y0 s)
  have e2 : E = (fun s => (Y s)⁻¹) * Mf := by
    funext s; rw [e]; simp only [Pi.mul_apply]; rw [inv_mul_cancel_left₀ (Y0 s)]
  conv_lhs => rw [e2]
  exact iteratedDeriv_mul hI.contDiff.contDiffAt hM.contDiff.contDiffAt

theorem log_le {y : ℝ} (y0 : 0 < y) : |Real.log y| ≤ y + y⁻¹ := by
  rw [abs_le]
  have h1 := Real.log_le_sub_one_of_pos y0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 y0)
  rw [Real.log_inv] at h2
  have := inv_pos.2 y0
  constructor <;> linarith

theorem two_le {y : ℝ} (y0 : 0 < y) : 1 ≤ y + y⁻¹ := by
  rcases le_total 1 y with h | h
  · linarith [inv_pos.2 y0]
  · linarith [(one_le_inv₀ y0).2 h]

theorem rpow_le {y : ℝ} (y0 : 0 < y) (σ : ℝ) : y ^ σ ≤ (y + y⁻¹) ^ ⌈|σ|⌉₊ := by
  have i0 := inv_pos.2 y0
  have b1 := two_le y0
  have hc := Nat.le_ceil |σ|
  rw [← Real.rpow_natCast]
  rcases le_total 1 y with h | h
  · calc y ^ σ ≤ y ^ (⌈|σ|⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h ((le_abs_self σ).trans hc)
      _ ≤ _ := Real.rpow_le_rpow y0.le (by linarith) (Nat.cast_nonneg _)
  · calc y ^ σ = y⁻¹ ^ (-σ) := by rw [Real.inv_rpow y0.le, Real.rpow_neg y0.le, inv_inv]
      _ ≤ y⁻¹ ^ (⌈|σ|⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ y0).2 h) ((neg_le_abs σ).trans hc)
      _ ≤ _ := Real.rpow_le_rpow i0.le (by linarith) (Nat.cast_nonneg _)

variable {𝕜 : Type} [RCLike 𝕜]

def auxiliaryCompatibilityDatum (i : ℕ) (s₀ : ℂ) (a : 𝕜ˣ) : ℂ := (-(Real.log (md a.val) : ℂ)) ^ i / ch (0, s₀) a

theorem continuous_logCharacter (hc : ModulusCharacterKernelRules) (i : ℕ) (s₀ : ℂ) : Continuous (auxiliaryCompatibilityDatum i s₀ : 𝕜ˣ → ℂ) := by
  obtain ⟨-, mp, mc, hch, -⟩ := hc 𝕜
  refine Continuous.div ?_ (hch (0, s₀)).1 fun a => ((hch (0, s₀)).2.2 a 1).2.1
  refine (Continuous.neg (continuous_ofReal.comp ?_)).pow i
  exact Continuous.log (mc.comp Units.continuous_val) fun a => (mp _ a.ne_zero).ne'

theorem norm_logCharacter_le (hc : ModulusCharacterKernelRules) {i m : ℕ} (him : i ≤ m) (s₀ : ℂ) (a : 𝕜ˣ) :
    ‖auxiliaryCompatibilityDatum i s₀ a‖ ≤ (md a.val + (md a.val)⁻¹) ^ (m + ⌈|(-s₀.re)|⌉₊) := by
  obtain ⟨-, mp, mc, hch, -⟩ := hc 𝕜
  have y0 := mp _ a.ne_zero
  have e := ((hch (0, s₀)).2.2 a 1).2.2.2.2.1
  rw [auxiliaryCompatibilityDatum, norm_div, e, norm_pow, norm_neg, norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← Real.rpow_neg y0.le, pow_add]
  refine mul_le_mul ?_ (rpow_le y0 _) (Real.rpow_nonneg y0.le _) (pow_nonneg (zero_le_one.trans (two_le y0)) _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (log_le y0) i).trans (pow_le_pow_right₀ (two_le y0) him)

theorem allσ {X : Type} [MeasurableSpace X] (α : Measure X) (f : X → ℂ) (d : X → ℝ) (d0 : ∀ x, 0 < d x) (ρ : ℝ)
    (hm : ∀ e : ℝ, AEStronglyMeasurable (fun x => f x * (d x ^ e : ℝ)) α)
    (h : ∀ ρ : ℝ, ∃ σ : ℝ, 0 < σ ∧ Integrable (fun x => f x * (d x ^ (σ + ρ) : ℝ)) α) :
    ∃ σ₀ : ℝ, ∀ σ : ℝ, σ₀ < σ → Integrable (fun x => f x * (d x ^ ρ : ℝ) * (d x ^ σ : ℝ)) α := by
  obtain ⟨σ₀, -, h0⟩ := h ρ
  refine ⟨σ₀, fun σ hσ => ?_⟩
  obtain ⟨σ', p', h1⟩ := h (ρ + σ)
  have e : (fun x => f x * (d x ^ ρ : ℝ) * (d x ^ σ : ℝ)) = fun x => f x * (d x ^ (σ + ρ) : ℝ) := funext fun x => by
    rw [mul_assoc, ← ofReal_mul, ← Real.rpow_add (d0 x), add_comm]
  rw [e]
  refine (h0.norm.add h1.norm).mono' (hm _) (.of_forall fun x => ?_)
  simp only [Pi.add_apply, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (d0 x).le _), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have p1 := Real.rpow_nonneg (d0 x).le (σ₀ + ρ)
  have p2 := Real.rpow_nonneg (d0 x).le (σ' + (ρ + σ))
  rcases le_total 1 (d x) with g | g
  · linarith [Real.rpow_le_rpow_of_exponent_le g (show σ + ρ ≤ σ' + (ρ + σ) by linarith)]
  · linarith [Real.rpow_le_rpow_of_exponent_ge (d0 x) g (show σ₀ + ρ ≤ σ + ρ by linarith)]

end GeneralLinearForms.Proofs₂.GodementJacquetKernelLeibniz
