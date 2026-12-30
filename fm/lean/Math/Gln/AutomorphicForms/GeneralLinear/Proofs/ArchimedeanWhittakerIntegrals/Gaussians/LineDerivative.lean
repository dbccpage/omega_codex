import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.SelfDuality

open Filter Complex MeasureTheory Set
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

def ce (ε : ℝ) (x : 𝕜) : ℂ := ((RCLike.re x : ℝ) : ℂ) + ((ε * RCLike.im x : ℝ) : ℂ) * I
def Q (y x : 𝕜) : ℂ := -(Real.pi * dd 𝕜 : ℂ) * ‖x‖ ^ 2 + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (x * y) : ℝ)
def E (ε : ℝ) (y : 𝕜) (n : ℕ) (x : 𝕜) : ℂ := ce ε x ^ n * cexp (Q y x)
def M [MeasurableSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) : Prop := Integrable (fun x : 𝕜 => ‖x‖ ^ n * Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2)) μ

theorem norm_ce_eq (ε : ℝ) (hε : ε * ε = 1) (x : 𝕜) : ‖ce ε x‖ = ‖x‖ := by
  rw [ce, Complex.norm_add_mul_I, ← Real.sqrt_sq (norm_nonneg x), RCLike.norm_sq_eq_def]
  congr 1
  have : (ε * RCLike.im x) ^ 2 = (ε * ε) * (RCLike.im x * RCLike.im x) := by ring
  rw [this, hε]; ring

theorem ce_add_smul (ε : ℝ) (x v : 𝕜) (t : ℝ) : ce ε (x + t • v) = ce ε x + t * ce ε v := by
  simp only [ce, map_add, RCLike.smul_re, RCLike.smul_im]; push_cast; ring

theorem Q_line (y x v : 𝕜) (t : ℝ) : Q y (x + t • v) = Q y x +
    t * (-(2 * Real.pi * dd 𝕜 : ℂ) * ((RCLike.re x * RCLike.re v + RCLike.im x * RCLike.im v : ℝ) : ℂ) + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (v * y) : ℝ))
    + (t : ℂ) ^ 2 * (-(Real.pi * dd 𝕜 : ℂ) * ‖v‖ ^ 2) := by
  have h : ∀ z : 𝕜, ((‖z‖ : ℂ)) ^ 2 = ((RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z : ℝ) : ℂ) := by
    intro z; rw [← RCLike.norm_sq_eq_def]; push_cast; ring
  simp only [Q, h, add_mul, smul_mul_assoc, map_add, RCLike.smul_re, RCLike.smul_im]; push_cast; ring

theorem Q_norm (y x : 𝕜) : ‖cexp (Q y x)‖ = Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  have : Q y x = ((-Real.pi * dd 𝕜 * ‖x‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * dd 𝕜 * RCLike.re (x * y) : ℝ) : ℂ) * I := by
    simp only [Q]; push_cast; ring
  rw [this]; simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem E_norm (ε : ℝ) (hε : ε * ε = 1) (y : 𝕜) (n : ℕ) (x : 𝕜) :
    ‖E ε y n x‖ = ‖x‖ ^ n * Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) := by
  rw [E, norm_mul, norm_pow, norm_ce_eq ε hε, Q_norm]

theorem E_cont (ε : ℝ) (y : 𝕜) (n : ℕ) : Continuous (E ε y n) := by
  unfold E ce Q
  have h1 : Continuous (RCLike.re : 𝕜 → ℝ) := RCLike.continuous_re
  have h2 : Continuous (RCLike.im : 𝕜 → ℝ) := RCLike.continuous_im
  fun_prop

theorem der (c cv q A B : ℂ) (n : ℕ) : HasDerivAt (fun t : ℝ => (c + (t : ℂ) * cv) ^ n * cexp (q + (t : ℂ) * A + (t : ℂ) ^ 2 * B))
    ((n : ℂ) * c ^ (n - 1) * cv * cexp q + c ^ n * (cexp q * A)) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ => (c + (t : ℂ) * cv) ^ n) ((n : ℂ) * (c + ((0 : ℝ) : ℂ) * cv) ^ (n - 1) * (1 * cv)) 0 :=
    ((h0.mul_const cv).const_add c).pow n
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (((2 : ℕ) : ℂ) * (((0 : ℝ) : ℂ)) ^ (2 - 1) * 1) 0 := h0.pow 2
  have h3 : HasDerivAt (fun t : ℝ => q + (t : ℂ) * A + (t : ℂ) ^ 2 * B) (1 * A + ((2 : ℕ) : ℂ) * (((0 : ℝ) : ℂ)) ^ (2 - 1) * 1 * B) 0 :=
    ((h0.mul_const A).const_add q).add (h2.mul_const B)
  have h4 := h1.mul h3.cexp
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => (c + (t : ℂ) * cv) ^ n * cexp (q + (t : ℂ) * A + (t : ℂ) ^ 2 * B)) h4 ?_
  simp

theorem E_line (ε : ℝ) (y : 𝕜) (n : ℕ) (x v : 𝕜) : HasLineDerivAt ℝ (E ε y n)
    ((n : ℂ) * ce ε v * E ε y (n - 1) x + (2 * Real.pi * I * dd 𝕜) * (RCLike.re (v * y) : ℝ) * E ε y n x
      - (2 * Real.pi * dd 𝕜 : ℂ) * ((RCLike.re v : ℝ) * ((RCLike.re x : ℝ) * E ε y n x) + (RCLike.im v : ℝ) * ((RCLike.im x : ℝ) * E ε y n x))) x v := by
  unfold HasLineDerivAt
  simp only [E, ce_add_smul, Q_line]
  refine (der _ _ _ _ _ n).congr_deriv ?_
  push_cast; ring

end GeneralLinearForms.Proofs₂.GaussianFourierTransform
