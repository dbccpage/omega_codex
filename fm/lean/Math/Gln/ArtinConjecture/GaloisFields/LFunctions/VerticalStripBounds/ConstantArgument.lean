import Mathlib.Analysis.SpecialFunctions.Complex.Arg
set_option autoImplicit false
open Complex

namespace ArtinGaloisProofs.a13

theorem arg_const (Λ : ℝ → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (h : ∀ y, Λ y = ω * (starRingEnd ℂ) (Λ y)) :
    ∃ θ : ℝ, ∀ y, (Complex.exp (-(θ * Complex.I)) * Λ y).im = 0 := by
  refine ⟨Complex.arg ω / 2, fun y => ?_⟩
  set θ : ℝ := Complex.arg ω / 2 with hθ
  have hωe : ω = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I ω
    rw [hω, Complex.ofReal_one, one_mul] at h1
    calc ω = Complex.exp (Complex.arg ω * Complex.I) := h1.symm
      _ = Complex.exp ((2 * θ : ℝ) * Complex.I) := by rw [hθ]; push_cast; ring_nf
  set z := Complex.exp (-(θ * Complex.I)) * Λ y with hz
  have hconj : (starRingEnd ℂ) z = z := by
    have hy := h y
    rw [hz, map_mul, ← Complex.exp_conj]
    have : (starRingEnd ℂ) (-(↑θ * I)) = (θ : ℂ) * I := by
      simp [Complex.conj_ofReal]
    rw [this]
    conv_rhs => rw [hy, hωe]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  exact Complex.conj_eq_iff_im.mp hconj

end ArtinGaloisProofs.a13
