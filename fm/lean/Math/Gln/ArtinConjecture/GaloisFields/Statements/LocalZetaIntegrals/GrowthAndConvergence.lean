import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.WhittakerSpan
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
def evalPolynomialMatrix {N d : ℕ} (R : Matrix (Fin d) (Fin d) (MvPolynomial (Fin N × Fin N) ℂ)) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := R.map (MvPolynomial.eval fun p => A p.1 p.2)
def PolHi : Prop := ∀ (N d : ℕ) (a : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (m : ℤ),
  IsHighestWeightRep₂ a ξ' → (∀ i, m ≤ a i) → ∃ R : Matrix (Fin d) (Fin d) (MvPolynomial (Fin N × Fin N) ℂ), ∀ g : GL (Fin N) ℂ,
    g.val.det ^ (-m) • ξ' g = evalPolynomialMatrix R g.val
def PolLo : Prop := ∀ (N d : ℕ) (a : Fin N → ℤ) (ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (m : ℤ),
  IsHighestWeightRep₂ a ξ' → (∀ i, a i ≤ m) → ∃ R : Matrix (Fin d) (Fin d) (MvPolynomial (Fin N × Fin N) ℂ), ∀ g : GL (Fin N) ℂ,
    g.val.det ^ m • (ξ' g⁻¹)ᵀ = evalPolynomialMatrix R g.val
def PullM : Prop := PolHi → PolLo → PullbackHasSumOfTheta
def Mod {x : LF} {n : ℕ} (f : x.G n → ℂ) : Prop := ∃ (C : ℝ) (M : ℕ), ∀ (g : x.G n) (R : ℝ), (∀ i j, ‖g.val i j‖ ≤ R) →
  (∀ i j, ‖g⁻¹.val i j‖ ≤ R) → ‖f g‖ ≤ C * R ^ M
def MatrixCoefficientModerateGrowth : Prop := ∀ (x : LF) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) a b, 0 < n →
  (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) → Mod fun g => B (σ.π g a) b
def GrW : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (D : Ms x), 0 < n → ∀ W ∈ σ.Wh D.ψ, Mod W
def Conv : Prop := ∀ (x : LF) (n : ℕ) (μ : Measure (x.G n)) (D : Ms x) (f : x.G n → ℂ) (φ : Fn x n), 0 < n →
  μ.IsHaarMeasure → Continuous f → Mod f → IsSchwartzVanishingIf false φ → IsSchwartzVanishingIf false (godementJacquetFourier D φ) ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    Integrable (fun g => φ g.val * f g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) μ
def ZSpanM : Prop := MatrixCoefficientModerateGrowth → GrW → Conv → ZSpan
def LocIdM : Prop := GrW → Conv → LocId
def JPSSInGodementJacquetSpanOfGrowth : Prop := MatrixCoefficientModerateGrowth → GrW → Conv → JPSSInGodementJacquetSpan
def Fact2M : Prop := MatrixCoefficientModerateGrowth → Conv → LocalBiequivariantFactorisation
end ArtinGalois.Z
