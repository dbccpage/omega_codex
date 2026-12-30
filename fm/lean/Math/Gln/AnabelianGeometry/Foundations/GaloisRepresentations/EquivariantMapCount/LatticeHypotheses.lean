import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Statements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
set_option synthInstance.maxHeartbeats 400000 in
def EquivariantMapCountLatticeHypotheses : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι →
  ∃ (p : Polynomial ℤ) (gE : Fin 4 → (Module.End ℚ_[l] E.toSv.Z)ˣ) (s : Fin 4 → (Module.End ℚ_[l] (Vp T φ θ))ˣ) (Tu : Fin 4 → (Module.End ℚ_[l] (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z))ˣ) (m n : ℤ),
  p.natDegree = (minpoly ℚ_[l] θ).natDegree ∧ Irreducible (p.map (Int.castRingHom ℚ_[l])) ∧ Polynomial.aeval (g none) p = 0 ∧
  (∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 (g none) ∧ (j ∈ MapSubgroupAlongEmbedding X E ι → IsInSaturation (MapSubgroupAlongEmbedding X E ι) ((Tu i).1 j) ∧ IsInSaturation (MapSubgroupAlongEmbedding X E ι) (j ∘ₗ g none))) ∧ PreservesLinearIndependence l (MapSubgroupAlongEmbedding X E ι) ∧
  Module.rank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E ι : Set (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z))) ≤ 4 * p.natDegree ∧ Tu 0 * Tu 1 = @Neg.neg _ (@Units.instNeg (Module.End ℚ_[l] (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z)) _ (by first | exact @NonUnitalNonAssocRing.toHasDistribNeg (Module.End ℚ_[l] (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z)) _ | exact @NonUnitalNonAssocRing.toHasDistribNeg _ (Module.End.instRing (R := ℚ_[l]) (N₁ := Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z)).toNonAssocRing.toNonUnitalNonAssocRing)) (Tu 1 * Tu 0) ∧ (Tu 0 ^ 2).1 = m ∧ (Tu 1 ^ 2).1 = n ∧
  (∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j)) ∧ (∃ j ∈ MapSubgroupAlongEmbedding X E ι, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (Vp T φ θ →ₗ[ℚ_[l]] E.toSv.Z)) j ≠ 0) ∧
  ∀ i, ((s i).1 = 1 ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j)) ∨
    ∃ σ, IsIsometryFixingField k₀ σ ∧ (s i).1 = g (some σ) ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∃ s'' : Module.End ℚ_[l] S'.Z,
      (∀ y z, X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (Pic.push (τ' σ) ∘ y) (s'' z)) ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j ∘ₗ s'')
def SizeBounds₂ : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ ι : Vp T φ θ →ₗ[ℚ_[l]] S.Z, CoverInclusionCondition X T ι → ActionFamilyCondition k₀ g (minpoly ℚ_[l] θ).natDegree
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem mapCount_of_sizeBounds (hCT : DimensionCount₃) (hPk : EquivariantMapCountLatticeHypotheses) (hFu : SizeBounds₂) : EquivariantMapCountStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  obtain ⟨p, gE, s, Tu, m, n, hdeg, hirr, haev, hT, hId, hrk, hac, hm, hn, hcm, hcomm, -⟩ :=
    hPk l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  have h := hCT l 0 E.toSv.Z (Vp T φ θ) (Vp T φ θ) p (g none) (g none) gE s (fun _ => 0) (MapSubgroupAlongEmbedding X E ι) Tu m n
    hirr haev hT hId hrk hac hm hn hcm hcomm
  exact ⟨hFu l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι, hdeg ▸ h.1⟩
end PadicSections.G.LocalCurveModels
