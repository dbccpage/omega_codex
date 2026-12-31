import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.LevelPoints
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
set_option synthInstance.maxHeartbeats 400000 in
def LatticeTransferPointsMem : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') φ' (N n : ℕ) g'
    (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), GoodChartCondition M' k₀ k τ' a → N ≠ 0 → IsActionFamily T' k₀ τ' φ' (N * θ) g' → Vp T' φ' (N * θ) ≠ ⊥ →
    Disjoint (Vp T' φ' (N * θ)) (LinearMap.range (Polynomial.aeval (mq T' φ') (minpoly ℚ_[l] (N * θ)))) → (∀ σ, IsIsometryFixingField k₀ σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' φ')) →
    ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k₀ σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) →
    (∀ j ∈ InducedHomLattice X' E, ∃ j' ∈ InducedHomLattice X' E, ∃ N' ≠ (0 : ℤ), ∀ y z z', X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N' • j z') →
    ∀ v ∈ Vp T' φ' (N * θ), T'.b v ∈ M'.SameDiscClasses
set_option synthInstance.maxHeartbeats 400000 in
theorem liftExistence_of_latticeTransferPointsMem (hPf : LatticeTransferPointsMem) : TransferLiftExists := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  have h := hPf l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  exact ⟨TateLiftLinearMap X' T' _ h, tateLiftLinearMap_coverInclusionCondition X' T' _ h⟩
set_option synthInstance.maxHeartbeats 400000 in
def TransferLiftPeriodsVanish : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') φ' (N n : ℕ) g'
    (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), GoodChartCondition M' k₀ k τ' a → N ≠ 0 → IsActionFamily T' k₀ τ' φ' (N * θ) g' → Vp T' φ' (N * θ) ≠ ⊥ →
    Disjoint (Vp T' φ' (N * θ)) (LinearMap.range (Polynomial.aeval (mq T' φ') (minpoly ℚ_[l] (N * θ)))) → (∀ σ, IsIsometryFixingField k₀ σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' φ')) →
    ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k₀ σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) →
    (∀ j ∈ InducedHomLattice X' E, ∃ j' ∈ InducedHomLattice X' E, ∃ N' ≠ (0 : ℤ), ∀ y z z', X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N' • j z') →
    ∀ ι' : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] S'.Z, CoverInclusionCondition X' T' ι' → ∀ v p, S'.V.lg p (S'.V.π (ι' v) - ((ε : ℤ) * l) ^ f • ι' v) = 0
set_option synthInstance.maxHeartbeats 400000 in
theorem transferLiftIsEigenvector_of_periodsVanish (hC2 : C2) (hD2 : D2) (hLg : TransferLiftPeriodsVanish) : TransferLiftIsEigenvector := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι' v
  have hG1 := (hD2 l Ω κ F' b M' k r' S'.D S'.K τ' S'.C X').1
  have h0 := (hC2 l f r' k ρ R S'.K P S'.D S'.C S'.V (S'.V.π (ι' v) - ((ε : ℤ) * l) ^ f • ι' v)).2
    (fun n => by obtain ⟨δ, hδ, h⟩ := hG1 n; exact ⟨δ, hδ, fun y hy hn => (h y hy hn).1⟩)
    (hLg l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι' v)
  exact sub_eq_zero.1 h0
end PadicSections.G.LocalCurveModels
