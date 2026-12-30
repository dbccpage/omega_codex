import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.ConjugationOnMaps
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
theorem mapCountData_of_parts (hDP : ExistsIntegralAnnihilatingPolynomial) (hDQ : ExistsQuaternionUnits) (hDW : WeilCommutatorNotUnipotent) (hDS : LatticesStableUnderActions) (hDI : EquivariantCountFirstDataStatement) (hDR : EquivariantMapCountDataBound) : EquivariantMapCountData := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  have xhDP := hDP l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨p, hdeg, hirr, haev⟩ := xhDP
  have xhDQ := hDQ l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨hu0, hu1, hanti, m, n, hm, hn⟩ := xhDQ
  have xhDW := hDW l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨σ₂, σ₃, m₂, m₃, w₂, w₃, u₂, u₃, hσ₂, hσ₃, hW₂, hW₃, hL₂, hL₃, hcI, hu₂, hu₃, hc₂, hc₃, hne⟩ := xhDW
  have xhDS := hDS l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  obtain ⟨hSa, hSw, hXq, hXw⟩ := xhDS
  have xG := conjugation_on_maps_not_unipotent (l := l) (V := V0) (W := E.toSv.Z) (IsIsometryFixingField k₀) g0 (MapSubgroupAlongEmbedding X E io0)
    (fun u => ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) (u.1 ∘ₗ j))
    (fun u σ => ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∃ s'' : Module.End ℚ_[l] S'.Z,
      (∀ y z, X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (Pic.push (τ' σ) ∘ y) (s'' z)) ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) (u.1 ∘ₗ j ∘ₗ s''))
    p _ m n hu0.unit hu1.unit w₂ w₃ u₂ u₃ σ₂ σ₃ hdeg (hDR l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0) hanti hm hn ⟨(hcI 0).1, (hcI 0).2, (hcI 1).1, (hcI 1).2⟩
    hu₂ hu₃ hc₂ hc₃ hσ₂ hσ₃ hne (fun j hj => ⟨(hSa j hj).1, (hSa j hj).2 0, (hSa j hj).2 1⟩)
    (fun j hj => hSw σ₂ m₂ w₂ hσ₂ hW₂ hL₂ j hj) (fun j hj => hSw σ₃ m₃ w₃ hσ₃ hW₃ hL₃ j hj)
    (hXq 0) (hXq 1) (hXw σ₂ m₂ w₂ hσ₂ hW₂ hL₂) (hXw σ₃ m₃ w₃ hσ₃ hW₃ hL₃)
  obtain ⟨gE, s, Tu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := xG
  have c1 : ∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 (g0 none) ∧ (j ∈ MapSubgroupAlongEmbedding X E io0 → IsInSaturation (MapSubgroupAlongEmbedding X E io0) ((Tu i).1 j) ∧ IsInSaturation (MapSubgroupAlongEmbedding X E io0) (j ∘ₗ g0 none)) := h1
  have c2 : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) ≤ 4 * p.natDegree := h2
  have c3 : Tu 0 * Tu 1 = @Neg.neg _ (@Units.instNeg (Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) _ (by first | exact @NonUnitalNonAssocRing.toHasDistribNeg (Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) _ | exact @NonUnitalNonAssocRing.toHasDistribNeg _ (Module.End.instRing (R := ℚ_[l]) (N₁ := V0 →ₗ[ℚ_[l]] E.toSv.Z)).toNonAssocRing.toNonUnitalNonAssocRing)) (Tu 1 * Tu 0) := h3
  have c4 : (Tu 0 ^ 2).1 = m := h4
  have c5 : (Tu 1 ^ 2).1 = n := h5
  have c6 : ∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j) := h6
  have c7 : ∃ j ∈ MapSubgroupAlongEmbedding X E io0, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V0 →ₗ[ℚ_[l]] E.toSv.Z)) j ≠ 0 := h7
  have c8 : ∀ i, ((s i).1 = 1 ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j)) ∨
    ∃ σ, IsIsometryFixingField k₀ σ ∧ (s i).1 = g0 (some σ) ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (r' : ℕ) (S' : Sv P r') (X' : ModelInDiscsAtInfinity M' τ' S'.C), GoodChartCondition M' k₀ k τ' a → ∃ s'' : Module.End ℚ_[l] S'.Z,
      (∀ y z, X'.PicardSequenceMapsTo y z → X'.PicardSequenceMapsTo (Pic.push (τ' σ) ∘ y) (s'' z)) ∧ ∀ j ∈ InducedHomLattice X' E, IsInSaturation (InducedHomLattice X' E) ((gE i).1 ∘ₗ j ∘ₗ s'') := h8
  have c9 : PreservesLinearIndependence l (MapSubgroupAlongEmbedding X E io0) := hDI l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hSc hR V0 hV0 io0 g0 hio hg0
  refine ⟨p, gE, s, Tu, m, n, ?_⟩
  exact ⟨hdeg, hirr, haev, c1, c9, c2, c3, c4, c5, c6, c7, c8⟩
end PadicSections.G.LocalCurveModels
