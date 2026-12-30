import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6h
open ArtinGalois.AsaiFamilyMasses

def AntidiagonalComplexLine {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (w : ℂ) : (Fin m → ℂ) × (Fin m → ℂ) :=
  (fun a => w * σ + t a * I, fun a => -(w * σ + t a * I))

theorem re_Ln_fst {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (w : ℂ) (a : Fin m) : ((AntidiagonalComplexLine σ t w).1 a).re = w.re * σ := by
  simp [AntidiagonalComplexLine]

theorem re_Ln_snd {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (w : ℂ) (a : Fin m) : ((AntidiagonalComplexLine σ t w).2 a).re = -(w.re * σ) := by
  simp [AntidiagonalComplexLine]

theorem Ln_one_eq_line {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) : AntidiagonalComplexLine σ t 1 = (line σ t, -line σ t) := by
  ext a <;> simp [AntidiagonalComplexLine, line]

theorem differentiable_Ln {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) : Differentiable ℂ (AntidiagonalComplexLine (m := m) σ t) := by
  unfold AntidiagonalComplexLine
  refine Differentiable.prodMk ?_ ?_
  · rw [differentiable_pi]; intro a; fun_prop
  · rw [differentiable_pi]; intro a; fun_prop

theorem reg_zero_Ln {m : ℕ} (ϑ σ : ℝ) (hσ : 0 < σ) (t : Fin m → ℝ) (w : ℂ) (hw : |w.re| < ϑ / 8 / σ) :
    Reg ϑ 0 (AntidiagonalComplexLine σ t w) := by
  have h1 : |w.re * σ| < ϑ / 8 := by
    rw [abs_mul, abs_of_pos hσ]; rwa [lt_div_iff₀ hσ] at hw
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [re_Ln_fst]; simpa using h1
  · rw [re_Ln_snd]; have := (abs_lt.mp h1).2; linarith

theorem exists_reg_Ln {m : ℕ} (ϑ σ : ℝ) (hϑ : 0 < ϑ) (hσ : 0 < σ) (t : Fin m → ℝ) (w : ℂ) (hw : -(ϑ / 8 / σ) < w.re) :
    ∃ σ' ≥ (0 : ℝ), Reg ϑ σ' (AntidiagonalComplexLine σ t w) := by
  have hw' : -(ϑ / 8) < w.re * σ := by
    have := mul_lt_mul_of_pos_right hw hσ
    rwa [neg_mul, div_mul_cancel₀ _ hσ.ne'] at this
  by_cases h : 0 ≤ w.re * σ
  · refine ⟨w.re * σ, h, fun a => ?_, fun a => ?_⟩
    · rw [re_Ln_fst]; simp; positivity
    · rw [re_Ln_snd]
      have : 0 < ϑ / 8 := by positivity
      linarith
  · push Not at h
    refine ⟨0, le_refl _, fun a => ?_, fun a => ?_⟩
    · rw [re_Ln_fst, sub_zero, abs_lt]; constructor <;> linarith
    · rw [re_Ln_snd]; linarith

theorem uniq {m : ℕ} (ϑ : ℝ) (hϑ : 0 < ϑ) (G₁ G₂ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (h₁ : DifferentiableOn ℂ G₁ {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z})
    (h₂ : DifferentiableOn ℂ G₂ {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z})
    (e : ∀ z, Reg ϑ 0 z → G₁ z = G₂ z) (σ : ℝ) (hσ : 0 ≤ σ) (t : Fin m → ℝ) :
    G₁ (line σ t, -line σ t) = G₂ (line σ t, -line σ t) := by
  rcases hσ.eq_or_lt with h0 | hpos
  · subst h0
    apply e
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp [line]; positivity
    · simp [line]; linarith
  · set Ω : Set ℂ := {w | -(ϑ / 8 / σ) < w.re} with hΩdef
    have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_re
    have hmap : Set.MapsTo (AntidiagonalComplexLine σ t) Ω {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z} := fun w hw => exists_reg_Ln ϑ σ hϑ hpos t w hw
    have d₁ : DifferentiableOn ℂ (G₁ ∘ AntidiagonalComplexLine σ t) Ω := h₁.comp (differentiable_Ln σ t).differentiableOn hmap
    have d₂ : DifferentiableOn ℂ (G₂ ∘ AntidiagonalComplexLine σ t) Ω := h₂.comp (differentiable_Ln σ t).differentiableOn hmap
    have hpos' : 0 < ϑ / 8 / σ := by positivity
    have h0 : (0 : ℂ) ∈ Ω := by simp [hΩdef]; linarith
    have hev : (G₁ ∘ AntidiagonalComplexLine σ t) =ᶠ[𝓝 0] (G₂ ∘ AntidiagonalComplexLine σ t) := by
      have ho : IsOpen {w : ℂ | |w.re| < ϑ / 8 / σ} := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
      filter_upwards [ho.mem_nhds (by simpa using hpos')] with w hw
      exact e _ (reg_zero_Ln ϑ σ hpos t w hw)
    have heq := (d₁.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq (d₂.analyticOnNhd hΩ)
      (convex_halfSpace_re_gt _).isPreconnected h0 hev
    have h1 : (1 : ℂ) ∈ Ω := by simp [hΩdef]; linarith
    have := heq h1
    simpa [Function.comp, Ln_one_eq_line] using this
end ArtinGaloisProofs.a12_l6h
