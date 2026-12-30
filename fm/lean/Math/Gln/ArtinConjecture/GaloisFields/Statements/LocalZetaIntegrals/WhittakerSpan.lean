import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap
open scoped Classical
noncomputable section
namespace ArtinGalois.Z
def ZSpan : Prop := ∀ (x : LF) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (D : Ms x)
  (a : σ.V) (b : τ.V) (φ : Fn x n), 2 ≤ n → σ.Generic → μ.IsHaarMeasure → (∀ g a b, B (σ.π g a) (τ.π g b) = B a b) →
  IsSchwartzVanishingIf false φ → ∃ (r : ℕ) (φ' : Fin r → Fn x n) (W : Fin r → x.G n → ℂ), (∀ i, IsSchwartzVanishingIf false (φ' i) ∧ W i ∈ σ.Wh D.ψ) ∧
    Far (godementJacquetZeta₂ μ φ fun g => B (σ.π g a) b) (fun s => ∑ i, godementJacquetZeta₂ μ (φ' i) (W i) s) ∧
    Far (godementJacquetZeta₂ μ (godementJacquetFourier D φ) fun g => B (σ.π g⁻¹ a) b) (fun s => ∑ i, godementJacquetZeta₂ μ (godementJacquetFourier D (φ' i)) (fun g => W i g⁻¹) s)
def LocId : Prop := ∀ (x : LF) (n : ℕ) (σ : Irr x n) (μ : Measure (x.G n)) (D : Ms x) (W : x.G n → ℂ) (φ : Fn x n),
  2 ≤ n → σ.Generic → μ.IsHaarMeasure → W ∈ σ.Wh D.ψ → IsSchwartzVanishingIf false φ →
  ∃ (r : ℕ) (V : Fin r → x.G n → ℂ), (∀ i, V i ∈ σ.Wh D.ψ) ∧
    Far (godementJacquetZeta₂ μ φ W) (fun s => ∑ i, RankinSelbergIntegralLowerRank D 0 (V i) (fun _ : x.G 1 => 1) s) ∧
    Far (godementJacquetZeta₂ μ (godementJacquetFourier D φ) fun g => W g⁻¹) (fun s => ∑ i, RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (V i))) (fun _ : x.G 1 => 1) s)
def GodementJacquetInJPSSOfLocalIdentity : Prop := ZSpan → LocId → GodementJacquetInJPSSSpan
end ArtinGalois.Z
