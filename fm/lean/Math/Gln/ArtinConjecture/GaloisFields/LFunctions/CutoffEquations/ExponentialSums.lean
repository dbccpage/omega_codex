import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.FourierInversion
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
set_option autoImplicit false
open MeasureTheory Complex
open scoped FourierTransform ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW

theorem hat_integrable (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ν : ℝ) :
    Integrable (fun θ : ℝ => exp (-(ν * (θ * I))) * hat η (θ * I)) := by
  have hS : 𝓕⁻ η = ⇑(𝓕⁻ (hc.toSchwartzMap hη : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) :=
    (SchwartzMap.fourierInv_coe (hc.toSchwartzMap hη)).symm
  have hF : Integrable (𝓕⁻ η) := by rw [hS]; exact SchwartzMap.integrable _
  have hg : Integrable (fun θ : ℝ => 𝓕⁻ η (θ / (2 * Real.pi))) := hF.comp_div (by positivity)
  simp only [hat]
  simp_rw [hat_eq_fourierInv]
  refine hg.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_exp]
  simp

theorem hat_inv' (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ν : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, exp (-(ν * (θ * I))) * hat η (θ * I) = η ν :=
  hat_inversion η hη hc ν

theorem op_expSum (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (σ : ℝ) (s : Finset ℝ)
    (f : ℝ → ℂ) (F : ℂ → ℂ) (hF : ∀ v : ℂ, v.re = σ → F v = ∑ ν ∈ s, f ν * exp (-(ν * v)))
    (u : ℂ) (hu : u.re = σ) : ArtinGalois.A9.op η F u = ∑ ν ∈ s, η ν * f ν * exp (-(ν * u)) := by
  simp only [ArtinGalois.A9.op]
  have h1 : ∀ θ : ℝ, F (u + θ * I) * hat η (θ * I) =
      ∑ ν ∈ s, (f ν * exp (-(ν * u))) * (exp (-(ν * (θ * I))) * hat η (θ * I)) := by
    intro θ
    rw [hF _ (by simp [hu]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_add, neg_add, Complex.exp_add]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun ν _ => (hat_integrable η hη hc ν).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [integral_const_mul, ← hat_inv' η hη hc ν]; ring

theorem op_expSum' {ι : Type} (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (σ : ℝ) (t : Finset ι)
    (ν : ι → ℝ) (f : ι → ℂ) (F : ℂ → ℂ) (hF : ∀ v : ℂ, v.re = σ → F v = ∑ k ∈ t, f k * exp (-(ν k * v)))
    (u : ℂ) (hu : u.re = σ) : ArtinGalois.A9.op η F u = ∑ k ∈ t, η (ν k) * f k * exp (-(ν k * u)) := by
  simp only [ArtinGalois.A9.op]
  have h1 : ∀ θ : ℝ, F (u + θ * I) * hat η (θ * I) =
      ∑ k ∈ t, (f k * exp (-(ν k * u))) * (exp (-(ν k * (θ * I))) * hat η (θ * I)) := by
    intro θ
    rw [hF _ (by simp [hu]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, neg_add, Complex.exp_add]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun k _ => (hat_integrable η hη hc (ν k)).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ← hat_inv' η hη hc (ν k)]; ring

theorem op_expSum2 {ι κ : Type} (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (σ : ℝ)
    (t₁ : Finset ι) (ν₁ : ι → ℝ) (f₁ : ι → ℂ) (t₂ : Finset κ) (ν₂ : κ → ℝ) (f₂ : κ → ℂ) (F : ℂ → ℂ)
    (hF : ∀ v : ℂ, v.re = σ → F v = ∑ k ∈ t₁, f₁ k * exp (-(ν₁ k * v)) + ∑ k ∈ t₂, f₂ k * exp (-(ν₂ k * v)))
    (u : ℂ) (hu : u.re = σ) : ArtinGalois.A9.op η F u =
      ∑ k ∈ t₁, η (ν₁ k) * f₁ k * exp (-(ν₁ k * u)) + ∑ k ∈ t₂, η (ν₂ k) * f₂ k * exp (-(ν₂ k * u)) := by
  have h := op_expSum' η hη hc σ (t₁.disjSum t₂) (Sum.elim ν₁ ν₂) (Sum.elim f₁ f₂) F
    (fun v hv => by rw [hF v hv, Finset.sum_disjSum]; rfl) u hu
  rw [h, Finset.sum_disjSum]; rfl

end ArtinGaloisProofs.FirstCutoffEquation
