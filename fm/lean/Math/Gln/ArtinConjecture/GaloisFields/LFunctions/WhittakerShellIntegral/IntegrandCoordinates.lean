import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.DilationMeasure
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.Measurability
set_option autoImplicit false
open MeasureTheory LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

def ShellIntegrandInCoordinates (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (a : Fin n → ℤ)
    (p : x.K × (x.K × (Fin (n - 1) → x.K))) : ℂ :=
  ShellIntegrandSubstituted D W s a p.2 * ((D.ψ (-(p.1 * r0 p.2.2)) : ℂ) * f p.1)

def K3 (D : Ms x) (W : x.G n → ℂ) (f : x.K → ℂ) (s : ℂ) (a : Fin n → ℤ) (t τ : x.K)
    (ρ : Fin (n - 1) → x.K) : ℂ :=
  ((‖τ‖⁻¹ : ℝ) : ℂ) * ShellIntegrandInCoordinates D W f s a (τ, (t / τ, ρ))

theorem pow_aux (hn : 2 ≤ n) (y : ℝ) : y ^ (-(n : ℤ)) * y ^ (n - 1) = y⁻¹ := by
  rcases eq_or_ne y 0 with h | h
  · subst h
    rw [zero_zpow _ (by omega), zero_mul, inv_zero]
  · rw [← zpow_natCast, ← zpow_add₀ h, Nat.cast_sub (by omega)]
    rw [show -(n : ℤ) + ((n : ℤ) - ((1 : ℕ) : ℤ)) = -1 by push_cast; ring, zpow_neg_one]

theorem Qt_eq_integral_integral_K3 {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) (t : x.K) :
    ShellQuotientIntegral D W Φ s a t = ∫ τ, ∫ ρ, K3 D W f s a t τ ρ ∂Measure.pi (fun _ => D.dx) ∂D.dx := by
  unfold ShellQuotientIntegral
  congr 1; ext τ
  rcases eq_or_ne τ 0 with hτ | hτ
  · subst hτ
    have := h.1
    simp [K3, zero_zpow _ (show (-(n : ℤ)) ≠ 0 by omega)]
  · rw [int_E D (n - 1) hτ]
    simp only [Ft_C0_inv_mul_uR h.1 h.2.1 s a t hτ, K3, ShellIntegrandInCoordinates]
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    rw [← pow_aux h.1 ‖τ‖]; push_cast; ring

theorem enorm_aux {y : ℝ} (hy : 0 ≤ y) (z : ℂ) : ‖(y : ℂ) * z‖ₑ = ENNReal.ofReal y * ‖z‖ₑ := by
  rw [enorm_mul, ← ofReal_norm (y : ℂ), Complex.norm_real, Real.norm_of_nonneg hy]

theorem qtE_eq_lintegral_lintegral {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (h : Ctx D W f m Φ) (s : ℂ)
    (a : Fin n → ℤ) (t : x.K) :
    QtE D W Φ s a t = ∫⁻ τ, ∫⁻ ρ, ‖K3 D W f s a t τ ρ‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dx := by
  unfold QtE
  congr 1; ext τ
  rcases eq_or_ne τ 0 with hτ | hτ
  · subst hτ
    have := h.1
    simp [K3, zero_zpow _ (show (-(n : ℤ)) ≠ 0 by omega)]
  · rw [lint_E D (n - 1) hτ]
    simp only [Ft_C0_inv_mul_uR h.1 h.2.1 s a t hτ, K3]
    simp only [enorm_aux (inv_nonneg.2 (norm_nonneg τ))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (zpow_nonneg (norm_nonneg τ) _), pow_aux h.1]
    rfl

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
