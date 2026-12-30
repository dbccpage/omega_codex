import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def uB {N : ℕ} (b : {p : Fin N × Fin N // p.1 < p.2} → ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j then Complex.I * (b ⟨(i, j), h⟩ : ℂ) else 0

def OrthogonalPeriodAtOnePos : Prop := ∀ (N : ℕ) (l : Fin N → ℤ), 0 < N → StrictMono l →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
    (∀ U : Set (Matrix.orthogonalGroup (Fin N) ℝ), IsOpen U → U.Nonempty → 0 < μ U) →
    let I := ∫ o, ArtinGalois.KA.vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) ∂μ
    I.im = 0 ∧ 0 < I.re
def UnipotentOrbitIntegrableOfDecay : Prop := ∀ (N κ : ℕ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (C : ℝ), 0 < N → N * N < κ →
  Continuous Φ → (∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) →
  ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
    Integrable (fun b : {p : Fin N × Fin N // p.1 < p.2} → ℝ => Φ (a⁻¹ * ((uB b)⁻¹ * (uB b).map conj) * a.map conj))
def CharacterFormFourierInjective : Prop := (∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℂ, (ψ z : ℂ) = Complex.exp (Complex.I * c * z.im)) ∧
  ∀ (m : ℕ) (f : (Fin m → ℝ) → ℂ), Continuous f → Integrable f →
    (∀ ξ : Fin m → ℝ, ∫ t, f t * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * t i)) = 0) → f = 0
def WhittakerColumnInduction : Prop := ∀ (N κ : ℕ) (C : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (ψ : AddChar ℂ Circle), 0 < N → N * N < κ →
  Continuous Φ → (∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) →
  Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  (∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
    Integrable (fun b : {p : Fin N × Fin N // p.1 < p.2} → ℝ => Φ (a⁻¹ * ((uB b)⁻¹ * (uB b).map conj) * a.map conj))) →
  (∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det → WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) = 0) →
    ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → Φ s = 0

def L2P : Prop := OrthogonalPeriodAtOnePos
def L2I : Prop := UnipotentOrbitIntegrableOfDecay
def L2F : Prop := CharacterFormFourierInjective
def L2C : Prop := CharacterFormFourierInjective → WhittakerColumnInduction
def WhittakerNonvanishingOfParts : Prop := ArtinGalois.KA.IncreasingWeightHaarBound → OrthogonalPeriodWellDefined → OrthogonalPeriodAtOnePos → UnipotentOrbitIntegrableOfDecay → WhittakerColumnInduction → WhittakerNonvanishingLargeWeightGap
end ArtinGalois.EllipticWhittakerLocal
