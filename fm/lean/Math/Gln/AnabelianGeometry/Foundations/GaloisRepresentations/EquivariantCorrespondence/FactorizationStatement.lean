import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.AutomorphismStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
def ExistsCorrespondenceForAutomorphism : Prop := NoDefect₂ → SR → ∀ (l : ℕ) [Fact l.Prime] (Ω F X : Type) [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X]
    (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l) τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) a a' (θ : ℂ_[l]) (N d : ℕ) (A : ArtinSchreierPicard.PicardTorsionPairMatrix T)
    (B : Fin d → ArtinSchreierPicard.PicardTorsionPairMatrix T') (ρ : Au l → ArtinSchreierPicard.M2 l), l ≠ 2 →
  ArtinSchreierPicard.Lo j k τ T a θ → ArtinSchreierPicard.IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A → Ac j k τ' → ArtinSchreierPicard.Cor a' → N ≠ 0 → ArtinSchreierPicard.ColumnsSpanEigenspace T' a' (N * θ) B →
  B ≠ 0 → (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T'.m (τ' σ) * T'.mt a' = T'.mt a' * T'.m (τ' σ) ∧
    ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) → A ≠ 0 →
  ∀ (κ : Type) [Field κ] (b : ConstantFieldWithResidueMap l Ω κ), b.j = j →
  ∀ (t : F) (ζ ζ' : ConstantPreservingAut₃ Ω F) (J : Finset F) (k₁ : FinitePadicSubfield l), Transcendental Ω t → ζ.σ t = t → (∀ σ, IsIsometryFixingField k σ → (τ σ).σ t = t) →
    (∀ s : ConstantPreservingAut₃ Ω F, Fx J s → s.σ * ζ.σ = ζ.σ * s.σ) →
    (∀ (M : GaussModel b F) (k' : FinitePadicSubfield l), ζ.σ M.t = M.t → k₁.1 ≤ k'.1 → IsSourceData T M k k' τ a θ ζ ζ') →
  ∃ (φ : Pic Ω F →+ Pic Ω X) (g : Option (Au l) → Module.End ℚ_[l] (Vp T a θ))
    (g' : Option (Au l) → Module.End ℚ_[l] (Vp T' a' (N * θ))) (ψ : Vp T a θ →ₗ[ℚ_[l]] Vp T' a' (N * θ)) (N' : ℤ),
    Vp T a θ = LinearMap.range (mq T (Pic.push ζ') - 1) ∧
    IsCorrespondence₂ φ ∧ N' ≠ 0 ∧ IsActionFamily T k τ a θ g ∧ IsActionFamily T' k τ' a' (N * θ) g' ∧ ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree ∧
    ψ ≠ 0 ∧ N • (ψ ∘ₗ g none) = g' none ∘ₗ ψ ∧ (∀ σ, IsIsometryFixingField k σ → ψ ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ) ∧
    ∀ v, v ∈ Vp T a θ → ∃ h : (mq T (Pic.push ζ') - 1) v ∈ Vp T a θ,
      φ (T.b v) = T'.b (N' • (ψ ⟨(mq T (Pic.push ζ') - 1) v, h⟩).1)
end PadicSections.G.LocalCurveModels
