import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.WhittakerNonvanishing
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def KFiniteNonvanishingLargeGap : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ), κ₀ ≤ κ → 1 ≤ κ → (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  ∀ (Φ w : Matrix (Fin N) (Fin N) ℂ → ℂ) (b : Matrix (Fin N) (Fin N) ℂ), IsUnit b.det → IsInPrincipalSeries l w → IsUnitaryGroupFinite w →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w {g | IsUnit g.det} → PhiOf μ (fun g => w (g * b)) Φ → WPhiInf ψ Φ ≠ 0 →
    (∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) →
    ∃ Φ' w' : Matrix (Fin N) (Fin N) ℂ → ℂ, IsInPrincipalSeries l w' ∧ IsUnitaryGroupFinite w' ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w' {g | IsUnit g.det} ∧
      PhiOf μ w' Φ' ∧ WPhiInf ψ Φ' ≠ 0 ∧ (∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ' ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
def KFiniteNonvanishingLargeGapClaim : Prop := KFiniteNonvanishingLargeGap
def TestFunctionOfLargeGapNonvanishing : Prop := KFiniteNonvanishingLargeGap → ArchimedeanTestFunctionOfWeak
end ArtinGalois.EllipticWhittakerLocal
