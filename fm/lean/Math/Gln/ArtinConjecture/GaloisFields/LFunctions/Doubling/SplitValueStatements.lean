import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.RamifiedZetaStatement
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def Cond (ψ : AddChar x.K Circle) (d : x.Kˣ) : Prop :=
  ∀ y : x.K, (∀ a : x.K, ‖a‖ ≤ 1 → ψ (a * y) = 1) ↔ ‖y‖ ≤ ‖((d⁻¹ : x.Kˣ) : x.K)‖

def DualAbs (ρ ρ₁ ρ' : Irr x n) (ν : x.Kˣ →* ℂˣ) : Prop :=
  ρ.IsDual ρ₁ ∧ (∀ t, (ν t : ℂ) = (‖(t : x.K)‖ : ℂ)) ∧ ρ₁.IsDetCharacterTwist ν ρ'

def GamProd : Prop := ∀ (L : LL) (D : Ms x) (ρ ρ₁ ρ' : Irr x n) (V V' : WD x n) (Φ : x.W) (ν ω : x.Kˣ →* ℂˣ),
  0 < n → DualAbs ρ ρ₁ ρ' ν → ρ.IsCentralCharacter ω → (L.r x n ρ).IsDual V → (L.r x n ρ').IsDual V' → LF.deg Φ = -1 →
  gam L D.ψ ρ V Φ 0 * gam L D.ψ ρ' V' Φ 0 = ω (-1)

def DoublingValueAtLevel : Prop := ∀ (L : LL) (D : Ms x) (σ τ ρ ρ₁ ρ' : Irr x n) (V' : WD x n) (Φ : x.W)
  (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c z : x.Kˣ) (χ χ' ω ξ ν : x.Kˣ →* ℂˣ) (U : Subgroup (x.G n))
  (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → IsOpen (U : Set (x.G n)) → IsCompact (U : Set (x.G n)) → μ U = 1 →
  Unitary σ → σ.Generic → IsInvariantPairing σ τ B → B ≠ 0 → σ.IsCentralCharacter ω → Continuous χ →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → (∀ t, (ξ t : ℂ) = (χ t : ℂ) ^ n * ω t) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ →
  DualAbs ρ ρ₁ ρ' ν → (L.r x n ρ').IsDual V' → LF.deg Φ = -1 → (∀ k ∈ U, σ.π k a = a) →
  LocalDoublingIntegral μ c χ (levelCosetTestFunction χ z U) (godementJacquetFourier D (levelCosetTestFunction χ z U)) (fun g => B (σ.π g a) b) =
    (ξ (-(c * z * z)) : ℂ) * (gam L D.ψ ρ' V' Φ 0)⁻¹ * B a b

def UnramifiedDoublingValue : Prop := ∀ (L : LL) (D : Ms x) (σ τ ρ ρ₁ ρ' : Irr x n) (Φ : x.W)
  (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (c d : x.Kˣ) (χ χ' ω ξ ν : x.Kˣ →* ℂˣ) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → μ (RamanujanSelberg.KO x.v n) = 1 → Cond D.ψ d →
  Unitary σ → σ.Generic → IsInvariantPairing σ τ B → B ≠ 0 → σ.IsCentralCharacter ω →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → (∀ t : x.Kˣ, ‖(t : x.K)‖ = 1 → χ t = 1) →
  (∀ t, (ξ t : ℂ) = (χ t : ℂ) ^ n * ω t) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ →
  DualAbs ρ ρ₁ ρ' ν → LF.deg Φ = -1 → (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k a = a) → (∀ k ∈ RamanujanSelberg.KO x.v n, τ.π k b = b) →
  LocalDoublingIntegral μ c χ integralMatricesIndicator (godementJacquetFourier D integralMatricesIndicator) (fun g => B (σ.π g a) b) * (L.r x n ρ).WeilDeligneLFactorInv Φ 0 * (L.r x n ρ').WeilDeligneLFactorInv Φ 0 =
    (ξ (c * d) : ℂ) * (‖(d : x.K)‖ : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) * B a b

def GamProdAll : Prop := ∀ (x : LF) (n : ℕ), @GamProd x n
def DoublingValueAtLevelOfFactorization : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingFactorizationCont x n → @LocalZetaValueAtLevel x n → @GamProd x n → @DoublingValueAtLevel x n
def UnramifiedDoublingValueOfFactorization : Prop := ∀ (x : LF) (n : ℕ), @LocalDoublingFactorizationCont x n → @UnramifiedSplitZetaIntegral x n → GodementJacquetLocal → @UnramifiedDoublingValue x n

end ArtinGalois.TDbl
