import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem lift_unique_of_Ic {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F)
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι ι' : V →ₗ[ℚ_[l]] S.Z) (h : CoverInclusionCondition X T ι) (h' : CoverInclusionCondition X T ι') : ι = ι' := by
  ext v n
  obtain ⟨h1, e1⟩ := h v n
  obtain ⟨h2, e2⟩ := h' v n
  exact e1.trans e2.symm
def EquivariantMapCountStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ActionFamilyCondition k₀ g (minpoly ℚ_[l] θ).natDegree ∧ Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E ι : Set (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z))) = 4 * (minpoly ℚ_[l] θ).natDegree
def EquivariantMapRangeStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → Vp T φ θ = LinearMap.range (mq T (Pic.push ζ') - 1)
def TateModuleLiftStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∃ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι
def LatticeTransferStatement : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T' : PicardTorsionBasis l Ω F') φ' (N n : ℕ) g'
    (ψ : Fin n → Vp T φ θ →ₗ[ℚ_[l]] Vp T' φ' (N * θ)), GoodChartCondition M' k₀ k τ' a → N ≠ 0 → IsActionFamily T' k₀ τ' φ' (N * θ) g' → Vp T' φ' (N * θ) ≠ ⊥ →
    Disjoint (Vp T' φ' (N * θ)) (LinearMap.range (Polynomial.aeval (mq T' φ') (minpoly ℚ_[l] (N * θ)))) → (∀ σ, IsIsometryFixingField k₀ σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' φ')) →
    ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ i, N • (ψ i ∘ₗ g none) = g' none ∘ₗ ψ i ∧ ∀ σ, IsIsometryFixingField k₀ σ → ψ i ∘ₗ g (some σ) = g' (some σ) ∘ₗ ψ i) →
    (∀ j ∈ InducedHomLattice X' E, ∃ j' ∈ InducedHomLattice X' E, ∃ N' ≠ (0 : ℤ), ∀ y z z', X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (φ' ∘ y) z' → j' z = N' • j z') →
    ∃ (ι' : Vp T' φ' (N * θ) →ₗ[ℚ_[l]] S'.Z) (c : Fin n → Polynomial ℚ_[l]), CoverInclusionCondition X' T' ι' ∧ (∀ v, S'.V.π (ι' v) = ((ε : ℤ) * l) ^ f • ι' v) ∧
      ∑ q, ψ q ∘ₗ Polynomial.aeval (g none) (c q) ≠ 0 ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (MapSubgroupAlongEmbedding X E ι) (j ∘ₗ ι' ∘ₗ ∑ q, ψ q ∘ₗ Polynomial.aeval (g none) (c q))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem equivariantMapCount_of_parts (hCt : EquivariantMapCountStatement) (hRa : EquivariantMapRangeStatement) (hIo : TateModuleLiftStatement) (hTr : LatticeTransferStatement) : EquivariantMapCountStatement₂ := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  obtain ⟨ι, hι⟩ := hIo l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  obtain ⟨hFu, hrk⟩ := hCt l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  exact ⟨ι, hι, hFu, hRa l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR, hrk, hTr l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι⟩
end PadicSections.G.LocalCurveModels
