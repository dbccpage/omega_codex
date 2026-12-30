import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.Defs
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def integralMatricesIndicator (l : Fin n → Fin n → x.K) : ℂ := if ∀ i j, ‖l i j‖ ≤ 1 then 1 else 0

def UnramifiedSplitZetaIntegral : Prop := ∀ (L : LL) (σ τ ρ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n))
  (χ χ' : x.Kˣ →* ℂˣ) (Φ : x.W) (a : σ.V) (b : τ.V),
  0 < n → μ.IsHaarMeasure → μ (RamanujanSelberg.KO x.v n) = 1 → Unitary σ → σ.Generic → IsInvariantPairing σ τ B →
  (∀ t, ‖(χ t : ℂ)‖ = ‖(t : x.K)‖ ^ ((n : ℝ) / 2)) → (∀ t : x.Kˣ, ‖(t : x.K)‖ = 1 → χ t = 1) →
  (∀ t, (χ' t : ℂ) = χ t * (‖(t : x.K)‖ : ℂ) ^ (-((n : ℂ) - 1) / 2)) → σ.IsDetCharacterTwist χ' ρ → LF.deg Φ = -1 →
  (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k a = a) → (∀ k ∈ RamanujanSelberg.KO x.v n, τ.π k b = b) →
  LocalZetaOnCoefficient μ χ integralMatricesIndicator (fun g => B (σ.π g a) b) * (L.r x n ρ).WeilDeligneLFactorInv Φ 0 = B a b

def UnramifiedZetaOfGodementJacquet : Prop := ∀ (x : LF) (n : ℕ), GodementJacquetUnramified → @CoefBd x n → @ConvBd x n → @UnramifiedSplitZetaIntegral x n

end ArtinGalois.TDbl
