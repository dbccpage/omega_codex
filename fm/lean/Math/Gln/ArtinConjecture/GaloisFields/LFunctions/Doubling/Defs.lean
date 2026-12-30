import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.LocalGodementJacquet
import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def Unitary (σ : Irr x n) : Prop := ∃ h : σ.V →ₗ⋆[ℂ] σ.V →ₗ[ℂ] ℂ,
  (∀ a b, h b a = star (h a b)) ∧ (∀ a, a ≠ 0 → 0 < (h a a).re) ∧ ∀ g a b, h (σ.π g a) (σ.π g b) = h a b

def IsInvariantPairing (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) : Prop := ∀ g a b, B (σ.π g a) (τ.π g b) = B a b

def IsMatrixSchwartz (φ : (Fin n → Fin n → x.K) → ℂ) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ

def Bsp (μ : Measure (x.G n)) (c : x.Kˣ) (χ : x.Kˣ →* ℂˣ) (φ φh : (Fin n → Fin n → x.K) → ℂ) (γ : x.G n) : ℂ :=
  (‖(c : x.K)‖ : ℂ) ^ (n ^ 2) * (χ (GeneralLinearGroup.det γ) : ℂ) *
    ∫ l, φ (l * γ).val * φh ((c : x.K) • l.val) * (‖l.val.det‖ : ℂ) ^ n ∂μ

def LocalDoublingIntegral (μ : Measure (x.G n)) (c : x.Kˣ) (χ : x.Kˣ →* ℂˣ) (φ φh : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) : ℂ :=
  ∫ γ, Bsp μ c χ φ φh γ * f γ ∂μ

def LocalDoublingIntegrand (c : x.Kˣ) (χ : x.Kˣ →* ℂˣ) (φ φh : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) (p : x.G n × x.G n) : ℂ :=
  (χ (GeneralLinearGroup.det p.1) : ℂ) * φ (p.2 * p.1).val * φh ((c : x.K) • p.2.val) * (‖p.2.val.det‖ : ℂ) ^ n * f p.1

def LocalZetaOnCoefficient (μ : Measure (x.G n)) (χ : x.Kˣ →* ℂˣ) (φ : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) : ℂ :=
  ∫ g, φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * f g ∂μ

def Z2 (μ : Measure (x.G n)) (χ : x.Kˣ →* ℂˣ) (φ' φ : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) : ℂ :=
  ∫ g', ∫ g, φ' g'.val * (χ (GeneralLinearGroup.det g') : ℂ) * φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * f (g' * g) ∂μ ∂μ

def gam (L : LL) (ψ : AddChar x.K Circle) (τ : Irr x n) (V' : WD x n) (Φ : x.W) (s : ℂ) : ℂ :=
  (L.r x n τ).eps L.ε Φ ψ s * (L.r x n τ).WeilDeligneLFactorInv Φ s / V'.WeilDeligneLFactorInv Φ (1 - s)

def DblConv : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) →
  IsMatrixSchwartz φ → IsMatrixSchwartz φ' →
  Integrable (fun g => φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b) μ ∧
  Integrable (LocalDoublingIntegrand c χ φ (godementJacquetFourier D φ') fun g => B (σ.π g a) b) (μ.prod μ)

def LocalDoublingUnfolding : Prop := ∀ (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ ω : x.Kˣ →* ℂˣ) (φ φh : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V),
  μ.IsHaarMeasure → IsInvariantPairing σ τ B → σ.IsCentralCharacter ω →
  Integrable (LocalDoublingIntegrand c χ φ φh fun g => B (σ.π g a) b) (μ.prod μ) →
  LocalDoublingIntegral μ c χ φ φh (fun g => B (σ.π g a) b) = (χ c : ℂ) ^ n * (ω c : ℂ) *
    ∫ l, ∫ u, φ u.val * (χ (GeneralLinearGroup.det u) : ℂ) * φh l.val * ((χ (GeneralLinearGroup.det l) : ℂ))⁻¹ *
      (‖l.val.det‖ : ℂ) ^ n * B (σ.π u a) (τ.π l b) ∂μ ∂μ

def LocalDoublingFactorization : Prop := ∀ (L : LL) (D : Ms x) (σ τ ρ : Irr x n) (V' : WD x n) (Φ : x.W) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ)
  (μ : Measure (x.G n)) (c : x.Kˣ) (χ χ' ω ξ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → B ≠ 0 → σ.IsCentralCharacter ω →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → (∀ t, (ξ t : ℂ) = (χ t : ℂ) ^ n * ω t) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ → (L.r x n ρ).IsDual V' →
  LF.deg Φ = -1 → IsMatrixSchwartz φ → IsMatrixSchwartz φ' →
  LocalDoublingIntegral μ c χ φ (godementJacquetFourier D φ') (fun g => B (σ.π g a) b) =
    (ξ c : ℂ) * gam L D.ψ ρ V' Φ 0 * Z2 μ χ φ' φ (fun g => B (σ.π g a) b)

end ArtinGalois.TDbl

namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ MeasureTheory
variable {x : LF} {n : ℕ}

def tm (D : Ms x) (m : Fin n → ℤ) : x.G n := GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => ((D.ϖ ^ m i : x.Kˣ) : x.K))
  (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _)

def SphBdT (D : Ms x) (θ : ℝ) (f : x.G n → ℂ) : Prop := ∃ C : ℝ, ∀ m : Fin n → ℤ, Antitone m →
  ∀ k₁ ∈ RamanujanSelberg.KO x.v n, ∀ k₂ ∈ RamanujanSelberg.KO x.v n,
    ‖f (k₁ * tm D m * k₂)‖ ≤ C * (x.q : ℝ) ^ (-(1 / 2 - θ) * ∑ i, ∑ j, if i < j then ((m i - m j : ℤ) : ℝ) else 0)

def SphBd (D : Ms x) (f : x.G n → ℂ) : Prop := ∃ θ : ℝ, θ < 1 / 2 ∧ SphBdT D θ f

def CoefBd : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V),
  0 < n → Unitary σ → σ.Generic → IsInvariantPairing σ τ B → SphBd D fun g => B (σ.π g a) b

def ConvBd : Prop := ∀ (D : Ms x) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c : x.Kˣ)
  (χ : x.Kˣ →* ℂˣ) (φ φ' : (Fin n → Fin n → x.K) → ℂ) (a : σ.V) (b : τ.V) (θ e : ℝ),
  0 < n → μ.IsHaarMeasure → IsInvariantPairing σ τ B → θ < 1 / 2 → SphBdT D θ (fun g => B (σ.π g a) b) →
  IsMatrixSchwartz φ → IsMatrixSchwartz φ' → (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ e) →
  (n / 2 - (1 / 2 - θ) < e → Integrable (fun g => φ g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π g a) b) μ) ∧
  (e = n / 2 → Integrable (LocalDoublingIntegrand c χ φ (godementJacquetFourier D φ') fun g => B (σ.π g a) b) (μ.prod μ))

def maximalCompactCosetTestFunction (χ : x.Kˣ →* ℂˣ) (z : x.Kˣ) (l : Fin n → Fin n → x.K) : ℂ :=
  if (∃ k ∈ RamanujanSelberg.KO x.v n, (k : Matrix (Fin n) (Fin n) x.K) = (z : x.K)⁻¹ • Matrix.of l) then
    (if h : (Matrix.of l).det ≠ 0 then (χ z : ℂ) ^ n * ((χ (Units.mk0 _ h) : ℂ))⁻¹ else 0) else 0

def ZvS : Prop := ∀ (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (z : x.Kˣ) (χ ω : x.Kˣ →* ℂˣ)
  (a : σ.V) (b : τ.V), μ.IsHaarMeasure → μ (RamanujanSelberg.KO x.v n) = 1 → σ.IsCentralCharacter ω →
  (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k a = a) →
  LocalZetaOnCoefficient μ χ (maximalCompactCosetTestFunction χ z) (fun g => B (σ.π g a) b) = (χ z : ℂ) ^ n * (ω z : ℂ) * B a b

end ArtinGalois.TDbl
