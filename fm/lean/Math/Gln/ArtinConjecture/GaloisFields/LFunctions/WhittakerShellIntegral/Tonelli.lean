import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.IntegrandCoordinates
set_option autoImplicit false
open MeasureTheory LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

theorem ae_ne0 (D : Ms x) : ∀ᵐ τ ∂D.dx, τ ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact measure_singleton (0 : x.K)

theorem r0_meas (hn : 2 ≤ n) : Measurable (fun ρ : Fin (n - 1) → x.K => r0 ρ) := by
  have : (fun ρ : Fin (n - 1) → x.K => r0 ρ) = fun ρ => ρ ⟨0, by omega⟩ := funext (r0_eq hn)
  rw [this]; exact measurable_pi_apply _

theorem measurable_Jf {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) : Measurable (ShellIntegrandInCoordinates D W f s a) := by
  unfold ShellIntegrandInCoordinates
  refine ((measurable_Af h.1 h.2.1.1 h.2.2.2 s a).comp measurable_snd).mul (Measurable.mul ?_ ?_)
  · have hc : Continuous fun y : x.K => (D.ψ y : ℂ) := continuous_subtype_val.comp D.cont
    exact hc.measurable.comp (measurable_fst.mul ((r0_meas h.1).comp measurable_snd.snd)).neg
  · exact h.2.1.2.1.continuous.measurable.comp measurable_fst

theorem measurable_k3 {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) :
    Measurable (fun q : (x.K × x.K) × (Fin (n - 1) → x.K) => K3 D W f s a q.1.1 q.1.2 q.2) := by
  unfold K3
  refine (Complex.measurable_ofReal.comp (measurable_fst.snd.norm.inv)).mul ((measurable_Jf h s a).comp ?_)
  exact measurable_fst.snd.prodMk ((measurable_fst.fst.div measurable_fst.snd).prodMk measurable_snd)

theorem chain {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) :
    ∫⁻ t, ∫⁻ τ, ∫⁻ ρ, ‖K3 D W f s a t τ ρ‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dx ∂D.dx =
      ∫⁻ p, ‖ShellIntegrandInCoordinates D W f s a p‖ₑ ∂D.dx.prod (D.dx.prod (Measure.pi fun _ => D.dx)) := by
  have hKe := (measurable_k3 h s a).enorm
  have hI : Measurable (fun p : x.K × x.K => ∫⁻ ρ, ‖K3 D W f s a p.1 p.2 ρ‖ₑ ∂Measure.pi (fun _ => D.dx)) :=
    hKe.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun t τ => ∫⁻ ρ, ‖K3 D W f s a t τ ρ‖ₑ ∂Measure.pi (fun _ => D.dx))
    hI.aemeasurable]
  have hJe := (measurable_Jf h s a).enorm
  rw [lintegral_prod _ hJe.aemeasurable]
  refine lintegral_congr_ae ((ae_ne0 D).mono fun τ hτ => ?_)
  dsimp only
  rw [lintegral_prod (fun z => ‖ShellIntegrandInCoordinates D W f s a (τ, z)‖ₑ) ((hJe.comp measurable_prodMk_left).aemeasurable), lint_K D hτ]
  simp only [K3, mul_div_cancel_left₀ _ hτ, enorm_aux (inv_nonneg.2 (norm_nonneg τ))]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), mul_inv_cancel₀ (norm_ne_zero_iff.2 hτ),
    ENNReal.ofReal_one, one_mul]

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
