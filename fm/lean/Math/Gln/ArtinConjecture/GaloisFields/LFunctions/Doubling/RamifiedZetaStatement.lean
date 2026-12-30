import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.ConvergenceBoundStatement
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.TDbl
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF} {n : ℕ}

def levelCosetTestFunction (χ : x.Kˣ →* ℂˣ) (z : x.Kˣ) (U : Subgroup (x.G n)) (l : Fin n → Fin n → x.K) : ℂ :=
  if (∃ k ∈ U, (k : Matrix (Fin n) (Fin n) x.K) = (z : x.K)⁻¹ • Matrix.of l) then
    (if h : (Matrix.of l).det ≠ 0 then (χ z : ℂ) ^ n * ((χ (Units.mk0 _ h) : ℂ))⁻¹ else 0) else 0

def LocalZetaValueAtLevel : Prop := ∀ (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (z : x.Kˣ) (χ ω : x.Kˣ →* ℂˣ)
  (U : Subgroup (x.G n)) (a : σ.V) (b : τ.V), μ.IsHaarMeasure → IsOpen (U : Set (x.G n)) →
  IsCompact (U : Set (x.G n)) → μ U = 1 → σ.IsCentralCharacter ω → (∀ k ∈ U, σ.π k a = a) →
  LocalZetaOnCoefficient μ χ (levelCosetTestFunction χ z U) (fun g => B (σ.π g a) b) = (χ z : ℂ) ^ n * (ω z : ℂ) * B a b

def LocalZetaValueAtLevelAll : Prop := ∀ (x : LF) (n : ℕ), @LocalZetaValueAtLevel x n

end ArtinGalois.TDbl
