import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.StrassmannWronskianStatements

namespace PadicSections
namespace B

def DlogCoefficientFrobenius : Prop :=
  ∀ (k : Type) [Field k] (q : ℕ) [Fact q.Prime] [CharP k q] (f : PowerSeries k),
    PowerSeries.constantCoeff f = 1 → ∀ M : ℕ,
      PowerSeries.coeff (q * M) (PowerSeries.X * PowerSeries.derivative (R := k) f * f⁻¹) =
        (PowerSeries.coeff M (PowerSeries.X * PowerSeries.derivative (R := k) f * f⁻¹)) ^ q

def RootOfUnitySubOnePowCongr : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ ζ : ℂ_[q], IsPrimitiveRoot ζ q →
    ‖(ζ - 1) ^ (q - 1) + (q : ℂ_[q])‖ ≤ ‖(q : ℂ_[q]) * (ζ - 1)‖

def DerivationPoleOrder : Prop :=
  ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (x : ℕ → ℕ → L),
    x 0 1 = 0 → x 0 2 ≠ 0 → (∀ r j, D (x r j) = x (r + 1) j - x r (j + 1) * x 1 1 / x 0 2) →
  ∀ K : ℕ, 2 ≤ K → ∀ r : ℕ → L, (∀ k, D (r k) = 0) → r K = 1 →
  ∃ P ∈ Algebra.adjoin ℤ (Set.range (fun rj : ℕ × ℕ => x rj.1 rj.2) ∪ Set.range r),
    x 0 2 ^ (2 * K - 3) * (∑ k ∈ Finset.range (K + 1), r k * (⇑D)^[k] (x 0 0)) =
      -((2 * K - 5).doubleFactorial : L) * x 1 1 ^ K * x 0 3 ^ (K - 2) + x 0 2 * P

def L6_der {R : Type} [Semiring R] (a : ℕ → R) : ℕ → R := fun n => ((n + 1 : ℕ) : R) * a (n + 1)

def PadicSeriesLinearRecurrence : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (K : ℕ) (μ : Fin K → ℂ_[q]),
    (∀ i, ‖μ i‖ < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))) →
  ∀ a : ℕ → ℂ_[q], Filter.Tendsto (fun n => ‖a n‖) Filter.atTop (nhds 0) →
    (∀ s : ℕ, ∑ k ∈ Finset.range (K + 1),
      (∏ i, (Polynomial.X - Polynomial.C (∑' n : ℕ, μ i ^ n / (n.factorial : ℂ_[q])))).coeff k *
        ∑' n, a n * ((s + k : ℕ) : ℂ_[q]) ^ n = 0) →
    (List.ofFn fun i : Fin K => fun b : ℕ → ℂ_[q] => L6_der b - μ i • b).foldr (· ∘ ·) id a = 0

end B
end PadicSections
