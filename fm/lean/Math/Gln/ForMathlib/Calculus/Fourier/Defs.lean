module

public import Mathlib
public import Gln.ForMathlib.Complements

@[expose] public section

noncomputable section
namespace Science.Fourier
open MeasureTheory Complex
open scoped Real RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def transform (f : E → ℂ) (k : E) : ℂ := ∫ r, exp (-(I * ⟪k, r⟫)) * f r

def inverse (F : E → ℂ) (r : E) : ℂ :=
  (((2 * π) ^ Module.finrank ℝ E)⁻¹ : ℝ) * ∫ k, exp (I * ⟪k, r⟫) * F k

def HasImage (n : ℕ) (f F : E → ℂ) : Prop :=
  Integrable F ∧ Integrable (fun k => ‖k‖ ^ n • F k) ∧ ∀ r, f r = inverse F r

def IsImage (T : 𝓢'(E, ℂ)) (F : E → ℂ) : Prop :=
  ∀ u : 𝓢(E, ℂ), Integrable (fun k => F k * inverse u k) ∧ T u = ∫ k, F k * inverse u k

def RepresentedBy (T : 𝓢'(E, ℂ)) (f : E → ℂ) : Prop :=
  ∀ u : 𝓢(E, ℂ), Integrable (fun r => f r * u r) ∧ T u = ∫ r, f r * u r

end Science.Fourier
