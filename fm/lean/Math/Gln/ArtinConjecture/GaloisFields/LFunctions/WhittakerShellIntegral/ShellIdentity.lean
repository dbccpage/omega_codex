import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.Tonelli
set_option autoImplicit false
open MeasureTheory LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

theorem step3 (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (a : Fin n → ℤ) {τ : x.K} (hτ : τ ≠ 0)
    (hJτ : Integrable (fun z => ShellIntegrandInCoordinates D W f s a (τ, z)) (D.dx.prod (Measure.pi fun _ => D.dx))) :
    ∫ t, ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx) ∂D.dx =
      ∫ z, ShellIntegrandInCoordinates D W f s a (τ, z) ∂D.dx.prod (Measure.pi fun _ => D.dx) := by
  rw [integral_prod _ hJτ, int_K D hτ]
  simp only [K3, mul_div_cancel_left₀ _ hτ]
  simp_rw [integral_const_mul]
  rw [← mul_assoc]
  have : (‖τ‖ : ℂ) * ((‖τ‖⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hτ)
  rw [this, one_mul]

theorem step6 (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (a : Fin n → ℤ)
    (z : x.K × (Fin (n - 1) → x.K)) :
    ∫ τ, ShellIntegrandInCoordinates D W f s a (τ, z) ∂D.dx = if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0 := by
  rw [shellIntegrand_pointwise_eq]
  simp only [ShellIntegrandInCoordinates, fc]
  rw [← integral_const_mul]
  congr 1; ext τ; ring

theorem main {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) (hfin : ∫⁻ t, QtE D W Φ s a t ∂D.dx ≠ ∞) :
    ∫ t, ShellQuotientIntegral D W Φ s a t ∂D.dx =
      ∫ z, (if InSh D a (CompanionTorusMatrix (n := n) z.1 z.2) then itg D W f s z else 0) ∂D.dx.prod (Measure.pi fun _ => D.dx) := by
  have hT : ∫⁻ p, ‖ShellIntegrandInCoordinates D W f s a p‖ₑ ∂D.dx.prod (D.dx.prod (Measure.pi fun _ => D.dx)) ≠ ∞ := by
    rw [← chain h s a]
    simpa only [qtE_eq_lintegral_lintegral h s a] using hfin
  have hJ : Integrable (ShellIntegrandInCoordinates D W f s a) (D.dx.prod (D.dx.prod (Measure.pi fun _ => D.dx))) :=
    ⟨(measurable_Jf h s a).aestronglyMeasurable, lt_top_iff_ne_top.2 hT⟩
  have hKe := (measurable_k3 h s a).enorm
  have hI : Measurable (fun p : x.K × x.K => ∫⁻ ρ, ‖K3 D W f s a p.1 p.2 ρ‖ₑ ∂Measure.pi (fun _ => D.dx)) :=
    hKe.lintegral_prod_right'
  have hLm : AEStronglyMeasurable
      (Function.uncurry fun t τ => ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx)) (D.dx.prod D.dx) :=
    (measurable_k3 h s a).aestronglyMeasurable.integral_prod_right'
  have hLf : ∫⁻ p, ‖Function.uncurry (fun t τ => ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx)) p‖ₑ
      ∂(D.dx.prod D.dx) < ∞ := by
    calc _ ≤ ∫⁻ p : x.K × x.K, ∫⁻ ρ, ‖K3 D W f s a p.1 p.2 ρ‖ₑ ∂Measure.pi (fun _ => D.dx) ∂(D.dx.prod D.dx) :=
          lintegral_mono fun p => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ∫⁻ τ, ∫⁻ ρ, ‖K3 D W f s a t τ ρ‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dx ∂D.dx :=
          lintegral_prod _ hI.aemeasurable
      _ = _ := chain h s a
      _ < ∞ := lt_top_iff_ne_top.2 hT
  have hL : Integrable (Function.uncurry fun t τ => ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx))
      (D.dx.prod D.dx) := ⟨hLm, hLf⟩
  calc ∫ t, ShellQuotientIntegral D W Φ s a t ∂D.dx
      = ∫ t, ∫ τ, ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx) ∂D.dx ∂D.dx :=
        integral_congr_ae (Eventually.of_forall fun t => Qt_eq_integral_integral_K3 h s a t)
    _ = ∫ τ, ∫ t, ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx) ∂D.dx ∂D.dx := integral_integral_swap hL
    _ = ∫ τ, ∫ z, ShellIntegrandInCoordinates D W f s a (τ, z) ∂D.dx.prod (Measure.pi fun _ => D.dx) ∂D.dx := by
        refine integral_congr_ae ?_
        filter_upwards [ae_ne0 D, hJ.prod_right_ae] with τ hτ hJτ
        exact step3 D W f s a hτ hJτ
    _ = ∫ z, ∫ τ, ShellIntegrandInCoordinates D W f s a (τ, z) ∂D.dx ∂D.dx.prod (Measure.pi fun _ => D.dx) :=
        integral_integral_swap (f := fun τ z => ShellIntegrandInCoordinates D W f s a (τ, z)) hJ
    _ = _ := integral_congr_ae (Eventually.of_forall fun z => step6 D W f s a z)

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
