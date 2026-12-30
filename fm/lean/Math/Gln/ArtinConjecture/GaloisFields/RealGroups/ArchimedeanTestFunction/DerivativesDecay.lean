import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.WhittakerNonvanishingConclusion
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

open Classical in
def rightDeriv₂ {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ → ℂ :=
  fun g => if IsUnit g.det then fderiv ℝ f g (g * Z) else 0

def word {N : ℕ} : List (Matrix (Fin N) (Fin N) ℂ) → (Matrix (Fin N) (Fin N) ℂ → ℂ) →
    Matrix (Fin N) (Fin N) ℂ → ℂ
  | [], f => f
  | Z :: Zs, f => rightDeriv₂ Z (word Zs f)

def Decay {N : ℕ} (κ : ℕ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
    ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
      C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))

def DerGoodSt : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (w : Matrix (Fin N) (Fin N) ℂ → ℂ) (Z : Matrix (Fin N) (Fin N) ℂ),
  IsInPrincipalSeries l w → IsUnitaryGroupFinite w → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w {g | IsUnit g.det} →
    IsInPrincipalSeries l (rightDeriv₂ Z w) ∧ IsUnitaryGroupFinite (rightDeriv₂ Z w) ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rightDeriv₂ Z w) {g | IsUnit g.det}

def DecayWordSt : Prop := ∀ N : ℕ, 0 < N → ∀ (l : Fin N → ℤ) (κ : ℕ), 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ (Φ w : Matrix (Fin N) (Fin N) ℂ → ℂ) (b : Matrix (Fin N) (Fin N) ℂ), IsUnit b.det → IsInPrincipalSeries l w → IsUnitaryGroupFinite w →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w {g | IsUnit g.det} → PhiOf μ (fun g => w (g * b)) Φ → Decay κ Φ →
    ∀ (Zs : List (Matrix (Fin N) (Fin N) ℂ)) (Φ' : Matrix (Fin N) (Fin N) ℂ → ℂ), PhiOf μ (word Zs w) Φ' → Decay κ Φ'

def CoreSt : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ), κ₀ ≤ κ → 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  ∀ (Φ w : Matrix (Fin N) (Fin N) ℂ → ℂ) (b : Matrix (Fin N) (Fin N) ℂ), IsUnit b.det → IsInPrincipalSeries l w → IsUnitaryGroupFinite w →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w {g | IsUnit g.det} → PhiOf μ (fun g => w (g * b)) Φ → Decay κ Φ →
    (∀ (Zs : List (Matrix (Fin N) (Fin N) ℂ)) (Φ' : Matrix (Fin N) (Fin N) ℂ → ℂ),
      PhiOf μ (word Zs w) Φ' → WPhiInf ψ Φ' = 0) → WPhiInf ψ Φ = 0

def L2DerGood : Prop := DerGoodSt
def L2DecayWord : Prop := DecayWordSt
def L2Core : Prop := CoreSt
def LargeGapNonvanishingOfDerivatives : Prop := DerGoodSt → DecayWordSt → CoreSt → KFiniteNonvanishingLargeGap
end ArtinGalois.EllipticWhittakerLocal
