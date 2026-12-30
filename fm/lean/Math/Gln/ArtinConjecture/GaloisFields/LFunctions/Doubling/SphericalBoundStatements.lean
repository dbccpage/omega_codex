import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedZetaStatement
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def expo (θ : ℝ) (m : Fin n → ℤ) : ℝ :=
  -(1 / 2) * (∑ i, ∑ j, if i < j then ((m i - m j : ℤ) : ℝ) else 0) +
    θ * ∑ i, (if i < Fin.rev i then ((m i - m (Fin.rev i) : ℤ) : ℝ) else 0)

def SphBdT2 (D : Ms x) (θ : ℝ) (f : x.G n → ℂ) : Prop := ∃ C : ℝ, ∀ m : Fin n → ℤ, Antitone m →
  ∀ k₁ ∈ RamanujanSelberg.KO x.v n, ∀ k₂ ∈ RamanujanSelberg.KO x.v n, ‖f (k₁ * tm D m * k₂)‖ ≤ C * (x.q : ℝ) ^ expo θ m

def CoefBd2 : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V),
  0 < n → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → ∃ θ : ℝ, θ < 1 / 2 ∧ SphBdT2 D θ fun g => B (σ.π g a) b

def ConvBd2 : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V) (θ e : ℝ),
  0 < n → μ.IsHaarMeasure → IsInvariantPairing σ τ B → Continuous χ → θ < 1 / 2 → SphBdT2 D θ (fun g => B (σ.π g a) b) →
  IsMatrixSchwartz φ → IsMatrixSchwartz φ' → (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ e) →
  (n / 2 - (1 / 2 - θ) < e → Integrable (fun g => φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b) μ) ∧
  (e = n / 2 → Integrable (LocalDoublingIntegrand c χ φ (godementJacquetFourier D φ') fun g => B (σ.π g a) b) (μ.prod μ))

def DblConv2 : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → Continuous χ →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → IsMatrixSchwartz φ → IsMatrixSchwartz φ' →
  Integrable (fun g => φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b) μ ∧
  Integrable (LocalDoublingIntegrand c χ φ (godementJacquetFourier D φ') fun g => B (σ.π g a) b) (μ.prod μ)

def LocalDoublingFactorizationCont : Prop := ∀ (L : LL) (D : Ms x) (σ τ ρ : Irr x n) (V' : WD x n) (Φ : x.W) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ)
  (μ : Measure (x.G n)) (c : x.Kˣ) (χ χ' ω ξ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → B ≠ 0 → σ.IsCentralCharacter ω → Continuous χ →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → (∀ t, (ξ t : ℂ) = (χ t : ℂ) ^ n * ω t) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ → (L.r x n ρ).IsDual V' →
  LF.deg Φ = -1 → IsMatrixSchwartz φ → IsMatrixSchwartz φ' →
  LocalDoublingIntegral μ c χ φ (godementJacquetFourier D φ') (fun g => B (σ.π g a) b) =
    (ξ c : ℂ) * gam L D.ψ ρ V' Φ 0 * Z2 μ χ φ' φ (fun g => B (σ.π g a) b)

def DblConvJ2 : Prop := ∀ (x : LF) (n : ℕ), @CoefBd2 x n → @ConvBd2 x n → @DblConv2 x n
def LocalDoublingFactorizationContOfBounds : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingUnfolding x n → @CoefBd2 x n → @ConvBd2 x n → GodementJacquetLocal → @LocalDoublingFactorizationCont x n
def UnramifiedZetaValueOfBounds : Prop := ∀ (x : LF) (n : ℕ), GodementJacquetUnramified → @CoefBd2 x n → @ConvBd2 x n → @UnramifiedSplitZetaIntegral x n

end ArtinGalois.TDbl
