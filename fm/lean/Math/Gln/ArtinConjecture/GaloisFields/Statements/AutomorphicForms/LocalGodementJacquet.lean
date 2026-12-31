import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutZ
open LocalCorrespondence
variable {x : LF} {n : ℕ}
instance instMeasurableSpaceG_artinConjecture : MeasurableSpace (x.G n) := borel _
def godementJacquetZeta₂ (μ : Measure (x.G n)) (φ : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) (s : ℂ) : ℂ :=
  ∫ g, φ g.val * f g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) ∂μ
def godementJacquetFourier (D : Ms x) (φ : (Fin n → Fin n → x.K) → ℂ) (u : Fin n → Fin n → x.K) : ℂ :=
  ∫ l, φ l * (D.ψ (Matrix.trace (Matrix.of u * Matrix.of l)) : ℂ) ∂Measure.pi fun _ => Measure.pi fun _ => D.dx
def GodementJacquetLocal : Prop := ∀ (L : LL) (x : LF) (D : Ms x) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ)
  (μ : Measure (x.G n)) (V' : WD x n) (Φ : x.W), 0 < n → μ.IsHaarMeasure → B ≠ 0 →
  (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) → (L.r x n σ).IsDual V' → LF.deg Φ = -1 →
  HasLocalFactors x {Ψ | ∃ a b φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
                   Ψ = (godementJacquetZeta₂ μ φ fun g => B (σ.π g a) b, godementJacquetZeta₂ μ (godementJacquetFourier D φ) fun g => B (σ.π g⁻¹ a) b)}
    ((L.r x n σ).WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) ((L.r x n σ).eps L.ε Φ D.ψ)
def GodementJacquetUnramified : Prop := ∀ (L : LL) (x : LF) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n))
  (Φ : x.W) (a : σ.V) (b : τ.V), μ.IsHaarMeasure → μ (RamanujanSelberg.KO x.v n) = 1 → (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) →
  LF.deg Φ = -1 → (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k a = a) → (∀ k ∈ RamanujanSelberg.KO x.v n, τ.π k b = b) → ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  godementJacquetZeta₂ μ (fun l => if ∀ i j, ‖l i j‖ ≤ 1 then 1 else 0) (fun g => B (σ.π g a) b) s * (L.r x n σ).WeilDeligneLFactorInv Φ s = B a b
end ArtinGalois.AutZ
