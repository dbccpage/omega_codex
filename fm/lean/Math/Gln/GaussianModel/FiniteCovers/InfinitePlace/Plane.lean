import Gln.GaussianModel.FiniteCovers.Square.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

def expUnit (s : ℂ) : ℂˣ := .mk0 (Complex.exp s) (Complex.exp_ne_zero s)

@[simp] theorem coe_expUnit (s) : (expUnit s).1 = Complex.exp s := rfl
@[simp] theorem expUnit_zero : expUnit 0 = 1 := Units.ext Complex.exp_zero
theorem expUnit_add (s t) : expUnit (s + t) = expUnit s * expUnit t := Units.ext (Complex.exp_add s t)
theorem expUnit_nat_mul (n : ℕ) (s) : expUnit (n * s) = expUnit s ^ n := Units.ext (by simp [Complex.exp_nat_mul])
theorem expUnit_surjective : Function.Surjective expUnit := fun u => ⟨_, Units.ext (Complex.exp_log u.ne_zero)⟩
@[fun_prop] theorem continuous_expUnit : Continuous expUnit := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

class Plane.HasInfinity (P : Plane L Z) : Prop where
  periods : ∃ j, Z.pos j = 0 ∧ (∀ u, j * P.ι u * j⁻¹ = P.ι (star u)) ∧ ∀ v, (∀ z ∈ P.c.stab v, |Z.pos z| < Real.log 2 → Z.pos z = 0) ∨
    ∃ g, ∀ z ∈ P.c.stab v, ∃ u, z = g * P.ι u * g⁻¹ ∨ z = g * (j * P.ι u) * g⁻¹
  finite : P.c.κTotal (Z.pos ⁻¹' {0}) ≠ ∞
  lintegral_le (b : ℝ) : ∃ C : ℝ≥0, ∀ (f : Z → ℝ≥0∞) (M) (m : ℕ → ℝ≥0∞), (∀ z, |Z.pos z| ≤ b → f z ≤ M) →
    (∀ k g u, ‖u.1 - 1‖ ≤ 2⁻¹ ^ k → f (g * P.ι u * g⁻¹) ≤ m k) → ∫⁻ z in {z | |Z.pos z| ≤ b}, f z ∂P.c.κTotal ≤ C * (M + ∑' k, m k)

structure Local.Gauss (Λ : Local Z) where
  H : OpenSubgroup Z
  index : H.toSubgroup.index = 2
  χ : Z → ℂ
  continuous : Continuous χ
  zero {z} : z ∉ H → χ z = 0
  mul {x} (y) : x ∈ H → χ (x * y) = χ x * χ y
  norm {z} : z ∈ H → ‖χ z‖ ^ 2 = Z.exp z
  real (t : ℝ) : χ (Z.real t) = Real.exp (t / 2)
  outer {g} (z) : g ∉ H → χ (g * z * g⁻¹) = conj (χ z)
  frobenius : ∀ᶠ p in cofinite, ∀ z, IsConj (Λ.cls p) z → (z ∈ H ↔ p.1 % 4 = 1) ∧ ∃ π : GaussianInt, χ z = π
  infinity (u) : χ (Λ.ι u) = u

end FiniteCoverTheory
