import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.LatticeHypotheses
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
set_option synthInstance.maxHeartbeats 400000 in
def EquivariantMapCountData : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (_Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g → ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∃ (p : Polynomial ℤ) (gE : Fin 4 → (Module.End ℚ_[l] E.toSv.Z)ˣ) (s : Fin 4 → (Module.End ℚ_[l] V0)ˣ) (Tu : Fin 4 → (Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z))ˣ) (m n : ℤ),
  p.natDegree = (minpoly ℚ_[l] θ).natDegree ∧ Irreducible (p.map (Int.castRingHom ℚ_[l])) ∧ Polynomial.aeval (g0 none) p = 0 ∧
  (∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 (g0 none) ∧ (j ∈ MapSubgroupAlongEmbedding X E io0 → IsInSaturation (MapSubgroupAlongEmbedding X E io0) ((Tu i).1 j) ∧ IsInSaturation (MapSubgroupAlongEmbedding X E io0) (j ∘ₗ g0 none))) ∧ PreservesLinearIndependence l (MapSubgroupAlongEmbedding X E io0) ∧
  Module.rank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) ≤ 4 * p.natDegree ∧ Tu 0 * Tu 1 = @Neg.neg _ (@Units.instNeg (Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) _ (by first | exact @NonUnitalNonAssocRing.toHasDistribNeg (Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) _ | exact @NonUnitalNonAssocRing.toHasDistribNeg _ (Module.End.instRing (R := ℚ_[l]) (N₁ := V0 →ₗ[ℚ_[l]] E.toSv.Z)).toNonAssocRing.toNonUnitalNonAssocRing)) (Tu 1 * Tu 0) ∧ (Tu 0 ^ 2).1 = m ∧ (Tu 1 ^ 2).1 = n ∧
  (∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j)) ∧ (∃ j ∈ MapSubgroupAlongEmbedding X E io0, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) j ≠ 0) ∧
  ∀ i, ((s i).1 = 1 ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j)) ∨
    ∃ σ, IsIsometryFixingField k₀ σ ∧ (s i).1 = g0 (some σ) ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∃ s'' : Module.End ℚ_[l] S'.Z,
      (∀ y z, X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (Pic.push (τ' σ) ∘ y) (s'' z)) ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j ∘ₗ s'')
set_option synthInstance.maxHeartbeats 400000 in
theorem latticeHypotheses_of_mapCountData (hDa : EquivariantMapCountData) : EquivariantMapCountLatticeHypotheses := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  exact hDa l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR (Vp T φ θ) (fun v => ⟨fun h => ⟨h, fun n => (hι ⟨v, h⟩ n).fst⟩, fun h => h.1⟩) ι g hι hR
theorem mapCount_of_mapCountData (hCT : DimensionCount₃) (hDa : EquivariantMapCountData) (hFu : SizeBounds₂) : EquivariantMapCountStatement := mapCount_of_sizeBounds hCT (latticeHypotheses_of_mapCountData hDa) hFu
theorem equivariantMapCount_of_data (hDa : EquivariantMapCountData) (hIo : EquivariantMapCountData → TateModuleLiftStatement) (hRa : EquivariantMapRangeStatement) (hCt : EquivariantMapCountData → TateModuleLiftStatement → EquivariantMapCountStatement) (hTr : EquivariantMapCountData → TateModuleLiftStatement → LatticeTransferStatement) : EquivariantMapCountStatement₂ :=
  equivariantMapCount_of_parts (hCt hDa (hIo hDa)) hRa (hIo hDa) (hTr hDa (hIo hDa))
end PadicSections.G.LocalCurveModels
