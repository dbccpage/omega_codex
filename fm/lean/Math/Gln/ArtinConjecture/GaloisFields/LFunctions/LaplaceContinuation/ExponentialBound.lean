import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.IntegrableDecay
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Real
noncomputable section
namespace ArtinGaloisProofs.a12_s3

section
variable {Φ : ℂ → ℂ} {θ K : ℝ}

theorem K_nonneg (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    (hθ : 0 < θ) : 0 ≤ K := by
  have h := hg (-2) (by simp) (by simp; linarith)
  have h0 : 0 ≤ K * Real.exp (-((-2 : ℂ).im ^ 2) / 2) := le_trans (norm_nonneg _) h
  exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)

theorem strip_bound (hθ : 0 < θ) (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    (x : ℂ) : ∃ C : ℝ, ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w * exp (x * w)‖ ≤ C * (1 + w.im ^ 2)⁻¹ := by
  obtain ⟨C, hC, h⟩ := gauss_inv (a := 1 / 2) (by norm_num) |x.im|
  have hK := K_nonneg hg hθ
  set c := 2 + θ
  refine ⟨K * Real.exp (|x.re| * c) * C, fun w h1 h2 => ?_⟩
  have hre : |w.re| ≤ c := by rw [abs_le]; constructor <;> linarith
  rw [norm_mul, Complex.norm_exp]
  have e1 : (x * w).re ≤ |x.re| * c + |x.im| * |w.im| := by
    rw [Complex.mul_re]
    have a1 : x.re * w.re ≤ |x.re| * c := by
      calc x.re * w.re ≤ |x.re * w.re| := le_abs_self _
        _ = |x.re| * |w.re| := abs_mul _ _
        _ ≤ |x.re| * c := by gcongr
    have a2 : -(x.im * w.im) ≤ |x.im| * |w.im| := by
      rw [← abs_mul]; exact neg_le_abs _
    linarith
  calc ‖Φ w‖ * Real.exp (x * w).re ≤ K * Real.exp (-(w.im ^ 2) / 2) * Real.exp (|x.re| * c + |x.im| * |w.im|) := by
        gcongr; exact hg w h1 h2
    _ = K * Real.exp (|x.re| * c) * Real.exp (-(1 / 2) * w.im ^ 2 + |x.im| * |w.im|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ K * Real.exp (|x.re| * c) * (C * (1 + w.im ^ 2)⁻¹) := by gcongr; exact h _
    _ = _ := by ring

theorem line_cont (hd : DifferentiableOn ℂ Φ {w | w.re < θ}) {σ : ℝ} (hσ : σ < θ) (x : ℂ) :
    Continuous fun s : ℝ => Φ (σ + s * I) * exp (x * (σ + s * I)) := by
  have hc : Continuous fun s : ℝ => Φ (σ + s * I) := by
    refine (hd.continuousOn.comp_continuous (by fun_prop) fun s => ?_)
    show (σ + s * I : ℂ).re < θ
    simpa using hσ
  exact hc.mul (Complex.continuous_exp.comp (by fun_prop))

theorem shift (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ θ / 2) (x : ℂ) :
    ∫ s : ℝ, Φ ((-2 : ℝ) + s * I) * exp (x * ((-2 : ℝ) + s * I)) = ∫ s : ℝ, Φ (σ + s * I) * exp (x * (σ + s * I)) := by
  obtain ⟨C, hC⟩ := strip_bound hθ hg x
  have hsub : {w : ℂ | -2 ≤ w.re ∧ w.re ≤ σ} ⊆ {w | w.re < θ} := fun w hw => by
    simp only [Set.mem_setOf_eq] at *; linarith [hw.2]
  refine (ArtinGaloisProofs.DeterminantLineShift.line_shift (fun w => Φ w * exp (x * w)) (-2) σ C h1 ?_ ?_ ?_).symm
  · exact ((hd.mono hsub).continuousOn).mul (Continuous.continuousOn (by fun_prop))
  · exact ((hd.mono (fun w hw => hsub ⟨le_of_lt hw.1, le_of_lt hw.2⟩)).mul
      (Differentiable.differentiableOn (by fun_prop)))
  · intro w a1 a2; exact hC w a1 (by linarith)

theorem line_exp (hθ : 0 < θ) (hd : DifferentiableOn ℂ Φ {w | w.re < θ})
    (hg : ∀ w : ℂ, -2 ≤ w.re → w.re ≤ θ / 2 → ‖Φ w‖ ≤ K * Real.exp (-(w.im ^ 2) / 2))
    {σ : ℝ} (h1 : -2 ≤ σ) (h2 : σ ≤ θ / 2) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
    ‖∫ s : ℝ, Φ (σ + s * I) * exp ((y + η * I) * (σ + s * I))‖ ≤ C * Real.exp (σ * y) := by
  obtain ⟨C, hC⟩ := strip_bound hθ hg (η * I)
  refine ⟨|C| * Real.pi, by positivity, fun y => ?_⟩
  have hb : ∀ s : ℝ, ‖Φ (σ + s * I) * exp ((y + η * I) * (σ + s * I))‖ ≤
      (Real.exp (σ * y) * |C|) * (1 + s ^ 2)⁻¹ := by
    intro s
    have e : exp ((y + η * I) * (σ + s * I)) = exp ((η * I) * (σ + s * I)) * exp ((σ * y : ℝ) + (s * y : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, ← mul_assoc, norm_mul, Complex.norm_exp]
    have hre : (((σ * y : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * I).re = σ * y := by simp
    rw [hre]
    have := hC (σ + s * I) (by simpa using h1) (by simpa using h2)
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add, add_zero] at this
    calc ‖Φ (↑σ + ↑s * I) * cexp (↑η * I * (↑σ + ↑s * I))‖ * Real.exp (σ * y)
        ≤ (|C| * (1 + s ^ 2)⁻¹) * Real.exp (σ * y) := by
          gcongr; exact this.trans (by gcongr; exact le_abs_self C)
      _ = _ := by ring
  have hm : AEStronglyMeasurable (fun s : ℝ => Φ (σ + s * I) * exp ((y + η * I) * (σ + s * I))) :=
    (line_cont hd (by linarith) _).aestronglyMeasurable
  have := (int_of_inv hm hb).2
  calc _ ≤ Real.exp (σ * y) * |C| * Real.pi := this
    _ = _ := by ring
end
end ArtinGaloisProofs.a12_s3
