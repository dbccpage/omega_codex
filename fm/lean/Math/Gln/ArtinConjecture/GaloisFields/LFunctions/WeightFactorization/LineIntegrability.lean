import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.SelectionOnLine
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FactorizationPieces
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationLines
open ArtinGalois.AW ArtinGalois.A9

theorem sep_int {𝕜 : Type} [RCLike 𝕜] {h : ℕ} (f1 : ℝ → 𝕜) (f2 : Fin h → ℝ → 𝕜) (f3 : ℝ → 𝕜) :
    ∫ t : LineParameters h, f1 t.1 * (∏ k, f2 k (t.2.1 k)) * f3 t.2.2 = (∫ x, f1 x) * (∏ k, ∫ x, f2 k x) * ∫ x, f3 x := by
  have h1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ((Fin h → ℝ) × ℝ))) f1
    (fun s => (∏ k, f2 k (s.1 k)) * f3 s.2)
  have h2 := integral_prod_mul (μ := (volume : Measure (Fin h → ℝ))) (ν := (volume : Measure ℝ))
    (fun x : Fin h → ℝ => ∏ k, f2 k (x k)) f3
  rw [← Measure.volume_eq_prod] at h1 h2
  rw [integral_fintype_prod_volume_eq_prod] at h2
  simp_rw [mul_assoc]
  rw [h1, h2]

theorem sep_integrable {𝕜 : Type} [RCLike 𝕜] {h : ℕ} {f1 : ℝ → 𝕜} {f2 : Fin h → ℝ → 𝕜} {f3 : ℝ → 𝕜}
    (h1 : Integrable f1) (h2 : ∀ k, Integrable (f2 k)) (h3 : Integrable f3) :
    Integrable fun t : LineParameters h => f1 t.1 * (∏ k, f2 k (t.2.1 k)) * f3 t.2.2 := by
  have hp : Integrable (fun x : Fin h → ℝ => ∏ k, f2 k (x k)) (volume : Measure (Fin h → ℝ)) := by
    rw [volume_pi]; exact Integrable.fintype_prod h2
  have hq := Integrable.mul_prod (μ := (volume : Measure (Fin h → ℝ))) (ν := (volume : Measure ℝ)) hp h3
  rw [← Measure.volume_eq_prod] at hq
  have hr := Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ((Fin h → ℝ) × ℝ))) h1 hq
  rw [← Measure.volume_eq_prod] at hr
  simp_rw [mul_assoc]
  exact hr

theorem line_exp {g : ℝ → ℂ} (hg : Integrable g) (x c : ℝ) :
    Integrable (fun t : ℝ => g t * exp (-((x : ℂ) * ((c : ℂ) + t * I)))) ∧
      ∫ t : ℝ, ‖g t * exp (-((x : ℂ) * ((c : ℂ) + t * I)))‖ = Real.exp (-(x * c)) * ∫ t : ℝ, ‖g t‖ := by
  have hn : ∀ t : ℝ, ‖g t * exp (-((x : ℂ) * ((c : ℂ) + t * I)))‖ = ‖g t‖ * Real.exp (-(x * c)) := fun t => by
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  refine ⟨?_, ?_⟩
  · refine (hg.norm.mul_const (Real.exp (-(x * c)))).mono'
      (hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun t => ?_)
    rw [hn]
  · simp_rw [hn]
    rw [integral_mul_const, mul_comm]

end ArtinGaloisProofs.WeightFactorizationLines
