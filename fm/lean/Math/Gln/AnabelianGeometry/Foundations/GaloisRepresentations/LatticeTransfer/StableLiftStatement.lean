import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.Statements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
set_option synthInstance.maxHeartbeats 400000 in
def StableLiftStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') φ' (N n : ℕ) g'
    (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), GoodChartCondition M' k₀ k τ' a → N ≠ 0 → IsActionFamily T' k₀ τ' φ' (N * θ) g' → Vp T' φ' (N * θ) ≠ ⊥ →
    Disjoint (Vp T' φ' (N * θ)) (LinearMap.range (Polynomial.aeval (mq T' φ') (minpoly ℚ_[l] (N * θ)))) → (∀ σ, IsIsometryFixingField k₀ σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' φ')) →
    ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k₀ σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) →
    (∀ j ∈ InducedHomLattice X' E, ∃ j' ∈ InducedHomLattice X' E, ∃ N' ≠ (0 : ℤ), ∀ y z z', X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N' • j z') →
    ∃ (U0 : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])) (io : U0 →ₗ[ℚ_[l]] S'.Z), Vp T' φ' (N * θ) ≤ U0 ∧ (∀ u ∈ U0, mq T' φ' u ∈ U0) ∧ CoverInclusionCondition X' T' io ∧
      ∀ j ∈ Submodule.span ℚ_[l] (InducedHomLattice X' E : Set (S'.Z →ₗ[ℚ_[l]] E.toSv.Z)), j ∘ₗ io = 0 → j = 0

end PadicSections.G.LocalCurveModels
