import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def SplittingsLinearSymmetric : Prop := ForAllLayersUnderHypothesis fun p _ Q _ _ G U₀ => ∀ U ≤ U₀, IsOpen (U : Set Q) → IsRationalStableFamily G (sat ContinuousTwistedCocycles : Fa p U) ∧ IsRationalStableFamily G (sat TwistedCoboundaries : Fa p U) ∧ ∀ A C D C' D' : Fa p U, IsRationalStableFamily G A → IsRationalStableFamily G C → IsRationalStableFamily G D → IsRationalStableFamily G C' → IsRationalStableFamily G D' → IsRationalStableFamily G (pp C) ∧ IsRationalStableFamily G (sat (C ⊔ C')) ∧ IsRationalStableFamily G (sat (C ⊓ C')) ∧
  HoldsForSimpleQuotients G U₀ C ∧ (SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries C D ↔ SplitsOffThinSet G (sat ContinuousTwistedCocycles) TwistedCoboundaries C D) ∧ (SplitsOffThinSet G A TwistedCoboundaries C D → SplitsOffThinSet G C TwistedCoboundaries A D ∧ SplitsOffThinSet G A TwistedCoboundaries (pp D) (pp C) ∧ (C' ≤ C → D ≤ D' → SplitsOffThinSet G A TwistedCoboundaries C' D') ∧
    (SplitsOffThinSet G A TwistedCoboundaries C' D' → SplitsOffThinSet G A TwistedCoboundaries (sat (C ⊔ C')) (sat (D ⊔ D')) ∧ SplitsOffThinSet G A TwistedCoboundaries (sat (C ⊓ C')) (sat (D ⊓ D'))))
def SplittingFromCoveringToBlocks : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => ∀ O (h : IsOpenAbelianQuotient O U) (j : O →* U), ∀ K ≤ HomologyTrivialStabilizer p G O ⊓ HomologyTrivialStabilizer p G U, ∀ (ψ χ : Pt p U) A C (D : Submodule ℂ_[p] (O → ℂ_[p])), j = Subgroup.inclusion h.2.1 → Continuous ψ → Continuous χ → ψ.comp j ≠ 1 → χ.comp j ≠ 1 →
  (ψ * χ).comp j ≠ 1 → IsStableCocycleSubmodule (rs K U) ψ A → IsStableCocycleSubmodule (rs K U) χ C → IsStableCocycleSubmodule (rs K O ∪ rs (U.map MulAut.conj) O) ((ψ * χ).comp j) D → HasInvariantPrimitives (rs K O) (ψ.comp j) (χ.comp j) (A.map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries (χ.comp j)) (C.map (LinearMap.funLeft _ _ j)) D →
  HasInvariantPrimitives (rs K U) ψ χ A (TwistedCoboundaries χ) C (ContinuousTwistedCocycles (ψ * χ) ⊓ D.comap (LinearMap.funLeft _ _ j))
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) (U₀ O : Subgroup Q) (M : ∀ U : Subgroup Q, Fa p U)
def IsSpecialisingIdealTower : Prop := ∀ U ≤ U₀, O ≤ U → IsIdealFamily G (M U) ∧ (∀ k : U →* U, ⇑k ∈ rs (U₀.map MulAut.conj) U → ∀ ψ : Pt p U, Continuous ψ → ∀ c ∈ M U ψ, c ∘ k ∈ M U (ψ.comp k)) ∧ ∀ U' (h : IsOpenAbelianQuotient U' U), O ≤ U' →
  HoldsOffThinSet fun ψ => ∀ ω, ω = ψ.comp (Subgroup.inclusion h.2.1) → TwistedCoboundaries ω ⊔ up h.2.1 (M U) ψ = M U' ω ∧ HoldsOffThinSet fun χ => Module.finrank ℂ_[p] (M U' χ) = Module.finrank ℂ_[p] (M U' ω)
end
def I4 : Prop := ForAllLayersUnderHypothesis fun p _ _ _ _ G U₀ => ∀ O ≤ U₀, IsOpenCharacteristicSubgroup O → (∀ I : Fa p O, IsIdealFamily G I → (∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k)) → ∃ M, M O = I ∧ IsSpecialisingIdealTower G U₀ O M) ∧
  ∀ M M', IsSpecialisingIdealTower (p := p) G U₀ O M → (IsSpecialisingIdealTower G U₀ O M' → M O = M' O → ∀ U ≤ U₀, O ≤ U → M U = M' U) ∧ ∃ m, ∀ U ≤ U₀, O ≤ U → HoldsOffThinSet fun ψ => Module.finrank ℂ_[p] (M U ψ) = m * U.relIndex U₀ + 1
def OfI : Prop := BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ GenericSplittingDichotomy ∧ StableFamilyInclusion → SplittingFromCoveringToBlocks ∧ (SplittingsReadOnFiniteRegularForms → FT → SplittingsLinearSymmetric) ∧ (SplittingsLinearSymmetric → I1) ∧ (SplittingsReadOnFiniteRegularForms → FT → SplittingsLinearSymmetric → SplittingFromCoveringToBlocks → I2) ∧ (I2 → I4) ∧ (I1 → I4 → I3)
end ProPGrothendieck.VirtuallySolubleAction
