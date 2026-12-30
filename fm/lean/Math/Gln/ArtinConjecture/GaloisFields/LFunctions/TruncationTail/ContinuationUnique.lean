import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AsaiFamilyMasses

def Pth {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (ζ : ℂ) : (Fin m → ℂ) × (Fin m' → ℂ) :=
  (fun a => z.1 a - (1 - ζ) * σ, fun j => z.2 j + (1 - ζ) * σ)

theorem Pth_one {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) : Pth σ z 1 = z := by
  ext a <;> simp [Pth]

theorem Pth_diff {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) : Differentiable ℂ (Pth σ z) := by
  unfold Pth
  refine Differentiable.prodMk ?_ ?_
  · rw [differentiable_pi]; intro a; fun_prop
  · rw [differentiable_pi]; intro a; fun_prop

theorem re_path_fst {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (ζ : ℂ) (a : Fin m) :
    ((Pth σ z ζ).1 a).re = (z.1 a).re - (1 - ζ.re) * σ := by
  simp [Pth]

theorem re_path_snd {m m' : ℕ} (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (ζ : ℂ) (j : Fin m') :
    ((Pth σ z ζ).2 j).re = (z.2 j).re + (1 - ζ.re) * σ := by
  simp [Pth]

theorem Pth_reg {m m' : ℕ} (ϑ σ : ℝ) (hσ : 0 ≤ σ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (hz : Reg ϑ σ z) (ζ : ℂ)
    (hζ : 0 < ζ.re) : ∃ σ' ≥ (0 : ℝ), Reg ϑ σ' (Pth σ z ζ) := by
  refine ⟨ζ.re * σ, by positivity, fun a => ?_, fun j => ?_⟩
  · rw [re_path_fst]
    have := hz.1 a
    have e : (z.1 a).re - (1 - ζ.re) * σ - ζ.re * σ = (z.1 a).re - σ := by ring
    rw [e]; exact this
  · rw [re_path_snd]
    have := hz.2 j
    nlinarith

theorem continuation_unique_on_region {m m' : ℕ} (ϑ : ℝ) (G₁ G₂ : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ)
    (h₁ : DifferentiableOn ℂ G₁ {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z})
    (h₂ : DifferentiableOn ℂ G₂ {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z})
    (e : ∀ z, Reg ϑ 0 z → G₁ z = G₂ z) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (hz : ∃ σ ≥ (0 : ℝ), Reg ϑ σ z) :
    G₁ z = G₂ z := by
  obtain ⟨σ, hσ, hz⟩ := hz
  set Ω : Set ℂ := {w | 0 < w.re} with hΩdef
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hmap : Set.MapsTo (Pth σ z) Ω {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z} := fun w hw => Pth_reg ϑ σ hσ z hz w hw
  have d₁ : DifferentiableOn ℂ (G₁ ∘ Pth σ z) Ω := h₁.comp (Pth_diff σ z).differentiableOn hmap
  have d₂ : DifferentiableOn ℂ (G₂ ∘ Pth σ z) Ω := h₂.comp (Pth_diff σ z).differentiableOn hmap
  have hopen : IsOpen {y : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ 0 y} := by
    have e2 : {y : (Fin m → ℂ) × (Fin m' → ℂ) | Reg ϑ 0 y} =
        (⋂ i, {y : (Fin m → ℂ) × (Fin m' → ℂ) | |(y.1 i).re - 0| < ϑ / 8}) ∩
          ⋂ j, {y : (Fin m → ℂ) × (Fin m' → ℂ) | -0 - ϑ / 8 < (y.2 j).re} := by
      ext y; simp [Reg]
    rw [e2]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (isOpen_iInter_of_finite fun j => ?_)
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
  have h0 : Reg ϑ 0 (Pth σ z 0) := by
    refine ⟨fun a => ?_, fun j => ?_⟩
    · rw [re_path_fst]; have := hz.1 a; simpa using this
    · rw [re_path_snd]; have := hz.2 j; simp; linarith
  have hN : Pth σ z ⁻¹' {y | Reg ϑ 0 y} ∈ 𝓝 (0 : ℂ) :=
    (Pth_diff σ z).continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  set ζ₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hζ₀ : ζ₀ ∈ Ω := by simp [hΩdef, ζ₀]; linarith
  have hev : (G₁ ∘ Pth σ z) =ᶠ[𝓝 ζ₀] (G₂ ∘ Pth σ z) := by
    have hb : Metric.ball ζ₀ (r / 2) ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [hb] with w hw
    apply e
    apply hball
    rw [Metric.mem_ball] at hw ⊢
    calc dist w 0 ≤ dist w ζ₀ + dist ζ₀ 0 := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by
          refine add_lt_add_of_lt_of_le hw (le_of_eq ?_)
          simp [ζ₀, abs_of_pos hr]
      _ = r := by ring
  have heq := (d₁.analyticOnNhd hΩ).eqOn_of_preconnected_of_eventuallyEq (d₂.analyticOnNhd hΩ)
    (convex_halfSpace_re_gt _).isPreconnected hζ₀ hev
  have h1 : (1 : ℂ) ∈ Ω := by simp [hΩdef]
  have := heq h1
  simpa [Function.comp, Pth_one] using this

end ArtinGaloisProofs.MeanTailBound
