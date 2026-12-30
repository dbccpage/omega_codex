import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.AsaiFactor
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section uniq
variable {B : Base} (W : TowerWithFamilies B)

theorem path_mem {ϑ : ℝ} (hϑ : 0 < ϑ) {m1 m2 : ℕ} (z : (Fin m1 → ℂ) × (Fin m2 → ℂ)) {σ θ : ℝ} (hσ : 0 ≤ σ)
    (hθ : θ ≤ ϑ / 100) (hz1 : ∀ j, |(z.1 j).re - σ| ≤ θ) (hz2 : ∀ j, -σ - θ ≤ (z.2 j).re) (l : ℂ)
    (hl : l.re < σ + ϑ / 100) :
    ∃ σ' ≥ (0 : ℝ), Reg ϑ σ' ((fun j => z.1 j - l), (fun j => z.2 j + l)) := by
  by_cases h : l.re ≤ σ
  · refine ⟨σ - l.re, by linarith, fun j => ?_, fun j => ?_⟩
    · simp only [sub_re]
      have := hz1 j
      rw [show (z.1 j).re - l.re - (σ - l.re) = (z.1 j).re - σ by ring]
      linarith
    · simp only [add_re]; have := hz2 j; linarith
  · push Not at h
    refine ⟨0, le_rfl, fun j => ?_, fun j => ?_⟩
    · simp only [sub_re, sub_zero]
      have := abs_le.1 (hz1 j)
      rw [abs_lt]; constructor <;> linarith
    · simp only [add_re]; have := hz2 j; linarith

theorem near_mem {ϑ : ℝ} (hϑ : 0 < ϑ) {m1 m2 : ℕ} (z : (Fin m1 → ℂ) × (Fin m2 → ℂ)) {σ θ : ℝ}
    (hθ : θ ≤ ϑ / 100) (hz1 : ∀ j, |(z.1 j).re - σ| ≤ θ) (hz2 : ∀ j, -σ - θ ≤ (z.2 j).re) (l : ℂ)
    (hl : |l.re - σ| < ϑ / 100) :
    Reg ϑ 0 ((fun j => z.1 j - l), (fun j => z.2 j + l)) := by
  have hl' := abs_lt.1 hl
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [sub_re, sub_zero]
    have := abs_le.1 (hz1 j)
    rw [abs_lt]; constructor <;> linarith
  · simp only [add_re]; have := hz2 j; linarith

theorem mean_uniq {ϑ : ℝ} (hϑ : 0 < ϑ) (i : W.Fam) (f : W.K → ℂ) {m1 m2 : ℕ} (π : Fin m1 → B.Form)
    (ρ : Fin m2 → B.Form) {G1 G2 : (Fin m1 → ℂ) × (Fin m2 → ℂ) → ℂ} (h1 : IsMean W ϑ i f π ρ G1)
    (h2 : IsMean W ϑ i f π ρ G2) (z : (Fin m1 → ℂ) × (Fin m2 → ℂ)) {σ θ : ℝ} (hσ : 0 ≤ σ)
    (hθ : θ ≤ ϑ / 100) (hz1 : ∀ j, |(z.1 j).re - σ| ≤ θ) (hz2 : ∀ j, -σ - θ ≤ (z.2 j).re) : G1 z = G2 z := by
  set P : ℂ → (Fin m1 → ℂ) × (Fin m2 → ℂ) := fun l => ((fun j => z.1 j - l), (fun j => z.2 j + l)) with hP
  have hPd : Differentiable ℂ P := by
    refine Differentiable.prodMk ?_ ?_
    · rw [differentiable_pi]; intro j; fun_prop
    · rw [differentiable_pi]; intro j; fun_prop
  set D : Set ℂ := {l | l.re < σ + ϑ / 100} with hD
  have hDo : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  have hDc : IsPreconnected D := (convex_halfSpace_re_lt (σ + ϑ / 100)).isPreconnected
  have hmap : Set.MapsTo P D {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z} := fun l hl => path_mem hϑ z hσ hθ hz1 hz2 l hl
  have f1 : AnalyticOnNhd ℂ (G1 ∘ P) D := (h1.1.comp hPd.differentiableOn hmap).analyticOnNhd hDo
  have f2 : AnalyticOnNhd ℂ (G2 ∘ P) D := (h2.1.comp hPd.differentiableOn hmap).analyticOnNhd hDo
  have hσD : (σ : ℂ) ∈ D := by simp [hD]; linarith
  have hev : (G1 ∘ P) =ᶠ[𝓝 (σ : ℂ)] (G2 ∘ P) := by
    have hN : {l : ℂ | |l.re - σ| < ϑ / 100} ∈ 𝓝 (σ : ℂ) := by
      refine IsOpen.mem_nhds ?_ (by simp; linarith)
      exact isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
    filter_upwards [hN] with l hl
    have hr := near_mem hϑ z hθ hz1 hz2 l hl
    simp only [Function.comp]
    rw [h1.2 _ hr, h2.2 _ hr]
  have := f1.eqOn_of_preconnected_of_eventuallyEq f2 hDc hσD hev (show (0 : ℂ) ∈ D by simp [hD]; linarith)
  simpa [hP] using this

end uniq
end ArtinGaloisProofs.MeanTestStrip
