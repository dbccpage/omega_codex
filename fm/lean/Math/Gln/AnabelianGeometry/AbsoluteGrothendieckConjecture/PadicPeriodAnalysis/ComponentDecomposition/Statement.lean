import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

noncomputable section

open Classical in
def mvMahlerCoeff {R : Type*} [CommRing R] {g : ℕ} (f : (Fin g → ℤ) → R) (I : Fin g → ℕ) : R :=
  ∑ J ∈ Finset.Iic I,
    ((-1 : R) ^ (∑ i, (I i - J i)) * ∏ i, ((I i).choose (J i) : R)) * f (fun i => (J i : ℤ))

open Classical in
def congrClassIndicator {R : Type*} [CommRing R] {g : ℕ} (q : ℕ) (a : Fin g → ℤ) : (Fin g → ℤ) → R :=
  fun x => if ∀ i, (q : ℤ) ∣ x i - a i then 1 else 0

def indicatorMahlerCoeffDvd : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k g : ℕ) (a : Fin g → ℤ) (I : Fin g → ℕ),
    (p : ℤ) ^ (∑ i, I i / p ^ k) ∣ mvMahlerCoeff (congrClassIndicator (p ^ k) a : (Fin g → ℤ) → ℤ) I

def rootsOfUnityFourierMahler : Prop :=
  ∀ (K : Type) [Field K] (q : ℕ), 0 < q → ∀ ω : K, IsPrimitiveRoot ω q →
    ∀ (g : ℕ) (a : Fin g → ℤ) (I : Fin g → ℕ),
      ∑ j : Fin g → Fin q, ∏ i, ω ^ (-(a i * (j i : ℤ))) * (ω ^ (j i : ℕ) - 1) ^ (I i) =
        (q : K) ^ g * ((mvMahlerCoeff (congrClassIndicator q a : (Fin g → ℤ) → ℤ) I : ℤ) : K)

def polydiscSupEqGaussNorm : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    (Φ : Type) [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ],
    (∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖) →
    ∀ (g : ℕ) (P : MvPolynomial (Fin g) Φ) (r : Fin g → ℝ),
      (∀ i, ∃ c : C, c ≠ 0 ∧ ‖c‖ = r i) →
      ∀ M : ℝ, (∀ y : Fin g → C, (∀ i, ‖y i‖ ≤ r i) →
          ‖MvPolynomial.eval (fun i => algebraMap C Φ (y i)) P‖ ≤ M) →
        ∀ I : Fin g →₀ ℕ, ‖MvPolynomial.coeff I P‖ * I.prod (fun i n => r i ^ n) ≤ M

def binomialProjectorBound : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    (V : Type) [SeminormedAddCommGroup V] [IsUltrametricDist V] [NormedSpace C V]
    (p : ℕ), p.Prime → ‖(p : C)‖ = (p : ℝ)⁻¹ →
    ∀ (k g : ℕ) (D : (Fin g → ℕ) → V →ₗ[C] V) (s : ℝ), 1 ≤ s → s ^ (p ^ k) ≤ p →
      (∀ I v, ‖D I v‖ ≤ s ^ (∑ i, I i) * ‖v‖) →
      ∀ v : V, {I | D I v ≠ 0}.Finite →
        ∀ a : Fin g → ℤ,
          ‖∑ᶠ I, ((mvMahlerCoeff (congrClassIndicator (p ^ k) a : (Fin g → ℤ) → ℤ) I : ℤ) : C) • D I v‖
            ≤ (p : ℝ) ^ g * ‖v‖

def traceSpectralNormBound : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (x : E), ‖Algebra.trace F E x‖ ≤ spectralNorm F E x

def uniformComponentBound {Φ : ℕ → Type*} [∀ n, NormedField (Φ n)] (Φ0 : ∀ n, Subfield (Φ n))
    {Γ : ℕ → Type*} [∀ n, Fintype (Γ n)] (br : ∀ n, Γ n → Φ n) : Prop :=
  ∃ C : ℝ, ∀ n (f : Γ n → Φ n), (∀ a, f a ∈ Φ0 n) →
    ∀ a, ‖f a‖ ≤ C * ‖∑ b, br n b * f b‖

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
