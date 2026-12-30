import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
def ExistsCorrespondenceMatrixCorrection : Prop := NoDefect₂ → SR → ∀ (l : ℕ) [Fact l.Prime] (Ω F X : Type) [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X]
    (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l) τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) a a' (θ : ℂ_[l]) (N d : ℕ) (A : ArtinSchreierPicard.PicardTorsionPairMatrix T)
    (B : Fin d → ArtinSchreierPicard.PicardTorsionPairMatrix T') (ρ : Au l → ArtinSchreierPicard.M2 l), l ≠ 2 →
  ArtinSchreierPicard.Lo j k τ T a θ → ArtinSchreierPicard.IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A → Ac j k τ' → ArtinSchreierPicard.Cor a' → N ≠ 0 → ArtinSchreierPicard.ColumnsSpanEigenspace T' a' (N * θ) B →
  B ≠ 0 → (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T'.m (τ' σ) * T'.mt a' = T'.mt a' * T'.m (τ' σ) ∧
    ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) → A ≠ 0 →
  ∃ (φ : Pic Ω F →+ Pic Ω X) (Φ : Matrix (Fin T'.w) (Fin T.w) ℚ_[l]) (Q : Matrix (Fin T.w) (Fin T.w) ℂ_[l]) (J : Finset F)
    (c : Fin d → ℂ_[l]), IsCorrespondence₂ φ ∧ (∀ v, φ (T.b v) = T'.b (Φ *ᵥ v)) ∧
    Φ.map (algebraMap ℚ_[l] ℂ_[l]) * Q * A = ∑ n, c n • B n ∧
    (∀ v, T.mt a *ᵥ v = θ • v → (Φ.map (algebraMap ℚ_[l] ℂ_[l]) * Q) *ᵥ v = 0 → v = 0) ∧
    ∀ s : ConstantPreservingAut₃ Ω F, Fx J s → T.m s * Q = Q * T.m s ∧ T.m s * T.mt a = T.mt a * T.m s
end PadicSections.G.LocalCurveModels
