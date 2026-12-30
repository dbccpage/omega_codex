import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}
def IsInPrincipalSeries (l : Fin N → ℤ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ∀ b g : Matrix (Fin N) (Fin N) ℂ, b.BlockTriangular id → IsUnit b.det → IsUnit g.det →
    v (b * g) = (∏ j : Fin N, (b j j / conj (b j j)) ^ l j * ((‖b j j‖ : ℂ) ^ ((N : ℂ) - 1 - 2 * j.val))) * v g
def IsUnitaryGroupFinite (v : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ {f : Matrix (Fin N) (Fin N) ℂ → ℂ |
    ∃ k ∈ Matrix.unitaryGroup (Fin N) ℂ, f = fun g => v (g * k)})
def WPhiInf (ψ : AddChar ℂ Circle) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) : ℂ :=
  ∫ b : {p : Fin N × Fin N // p.1 < p.2} → ℝ,
    let u : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => if i = j then 1 else
      if h : i < j then Complex.I * (b ⟨(i, j), h⟩ : ℂ) else 0
    Φ (u⁻¹ * u.map conj) * conj ((ψ (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then u i j else 0) : ℂ))

def ArchimedeanTestFunctionExists : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ), κ₀ ≤ κ → 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  ∃ (Φ v : Matrix (Fin N) (Fin N) ℂ → ℂ), IsInPrincipalSeries l v ∧ IsUnitaryGroupFinite v ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} ∧
    (∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det →
      Φ (g⁻¹ * g.map conj) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ) ∧
    WPhiInf ψ Φ = 1 ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))

def L2 : Prop := ArtinGalois.KA.IncreasingWeightHaarBound → ArchimedeanTestFunctionExists
end ArtinGalois.EllipticWhittakerLocal
