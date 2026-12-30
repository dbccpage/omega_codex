import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) {U : Subgroup Q}
def JumpDivisors (Y : Fa p U) : Set (Set (Pt p U)) := {S | IsPrimeDivisorOfDisc S ∧ ∃ ψ ω, IsGenericPointOf S ψ ∧ ψ * ω = 1 ∧ ¬ (LargestSplitPart G Y ψ ⊓ pq ψ (LargestSplitPart G Y ω) = TwistedCoboundaries ψ ∧ HoldsOffThinSet fun χ => Module.finrank ℂ_[p] (LargestSplitPart G Y ψ) = Module.finrank ℂ_[p] (pp Y χ) ∧
  Module.finrank ℂ_[p] (LargestSplitPart G Y ω) = Module.finrank ℂ_[p] (pp Y χ))}
def ProjectorPolarDivisors (M : Fa p U) : Set (Set (Pt p U)) := {S | IsPrimeDivisorOfDisc S ∧ HoldsOffThinSubset S fun ψ => M ψ ⊓ pp M ψ ≠ TwistedCoboundaries ψ}
variable (U) (J L : ∀ U : Subgroup Q, Set (Set (Pt p U)))
def J2 : Prop := ∀ O (h : IsOpenAbelianQuotient O U), ∀ S' ∈ J O, ∀ S : Set (Pt p U), IsPrimeDivisorOfDisc S → (∀ ψ ∈ S, ψ.comp (Subgroup.inclusion h.2.1) ∈ S') → HoldsOffThinSet (fun ψ : Pt p U => ψ.comp (Subgroup.inclusion h.2.1) ∉ S') →
  ∃ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 ∧ (· * ζ) '' S ∈ J U
def J4 : Prop := ∀ O (h : IsOpenAbelianQuotient O U), (∀ S' ∈ L O, HoldsOffThinSet fun ψ : Pt p U => ψ.comp (Subgroup.inclusion h.2.1) ∉ S') ∧ ∀ S ∈ L U, ∃ S' ∈ L O, ∀ ψ ∈ S, ψ.comp (Subgroup.inclusion h.2.1) ∈ S'
def J5 : Prop := HoldsAtGeneralFiniteOrderPoints fun ψ : Pt p U => ∀ O (h : IsOpenAbelianQuotient O U), ψ.comp (Subgroup.inclusion h.2.1) = 1 → ∀ S ∈ L O, (∃ y, HoldsOffThinSet (fun χ : Pt p O => χ y ≠ 1) ∧ ∀ χ ∈ S, χ y = 1) ∨
  ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ s : Pt p O, Continuous s → (∀ y, c (Subgroup.inclusion h.2.1 y) = 0 → s y = 1) → ∀ χ ∈ S, χ * s ∈ S
end
def TranslateCount : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ (U₀ : Subgroup Q) (J L : ∀ U : Subgroup Q, Set (Set (Pt p U))), IsOpenCharacteristicSubgroup U₀ → (∀ U ≤ U₀, IsOpen (U : Set Q) → (J U).Finite ∧ (∀ S ∈ J U, IsPrimeDivisorOfDisc S ∧ ∀ k : U →* U, ⇑k ∈ rs P U → (·.comp k) '' S ∈ J U) ∧
  L U ⊆ J U ∧ J2 U J ∧ J4 U L ∧ J5 U L) → (∃ S ∈ L U₀, 1 ∈ S) → ∃ x, HoldsForPowersOnAllLayers p P x
def NoIdempotentAtTrivialCharacter : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ _ _ U => ∀ M : Fa p U, sat M = M → HoldsOffThinSet (fun ψ => M ψ ⊓ pp M ψ = TwistedCoboundaries ψ ∧ M ψ ≠ TwistedCoboundaries ψ ∧ M ψ ≠ ContinuousTwistedCocycles ψ) → ∃ S ∈ ProjectorPolarDivisors M, 1 ∈ S
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (N : Set (V → V)) (ψ χ : Pt p V) (Y : Submodule ℂ_[p] (V → ℂ_[p]))
def TensorHasNoCommonConstituent : Prop := ∃ b ∈ an N (TwistedCoboundaries (ψ * χ)) (ContinuousTwistedCocycles (ψ * χ)), ∀ S : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], S (⇑ψ - 1) = 0 → S.flip (⇑χ - 1) = 0 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ Y, (b.sum fun k a => a * S (v ∘ k) (c ∘ k)) = S v c
end
def SplittingsReadOnFiniteRegularForms : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ O => ∀ h (x : _ → O) (θ : _ →* SurfacePowerSeriesRing p h) (K : Subgroup (MulAut _)) (Y : Fa p O) (ψ χ : Pt p (O × O) → Pt p O) (Ψ₀ : Pt p (O × O)), IsUniversalSurfaceCharacter x θ → K ≤ HomologyTrivialStabilizer p G O → sat Y = Y → (∀ ω : Pt p O, Continuous ω → IsStableCocycleSubmodule (rs K O) ω (Y ω)) →
  (∀ Ψ, ψ Ψ = Ψ.comp (.inl _ _) ∧ χ Ψ = Ψ.comp (.inr _ _)) → Continuous Ψ₀ → ψ Ψ₀ ≠ 1 → χ Ψ₀ ≠ 1 → ψ Ψ₀ * χ Ψ₀ ≠ 1 → HoldsOffThinSet (fun ω => Module.finrank ℂ_[p] (Y ω) = Module.finrank ℂ_[p] (Y (χ Ψ₀))) → TensorHasNoCommonConstituent (rs K O) (ψ Ψ₀) (χ Ψ₀) (Y (χ Ψ₀)) →
  ∃ (n : ℕ) (σ : Fin n → _ → _ → Pt p (O × O) → O → ℂ_[p]), ∃ φ ∈ BoundedCharacterFunctions p (O × O), φ Ψ₀ ≠ 0 ∧ (∀ j a b y, (σ j a b · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ : Pt p (O × O), Continuous Ψ → (∀ j a b, σ j a b Ψ ∈ ContinuousTwistedCocycles (ψ Ψ * χ Ψ)) ∧
    (φ Ψ ≠ 0 → ∀ A C D, IsStableCocycleSubmodule (rs K O) (ψ Ψ) A → IsStableCocycleSubmodule (rs K O) (χ Ψ) C → C ≤ Y (χ Ψ) → IsStableCocycleSubmodule (rs K O) (ψ Ψ * χ Ψ) D → (HasInvariantPrimitives (rs K O) (ψ Ψ) (χ Ψ) A (TwistedCoboundaries (χ Ψ)) C D ↔ ∀ j, ∀ v ∈ A, ∀ c ∈ C, ∑ a, ∑ b, (v (x a) * c (x b)) • σ j a b Ψ ∈ D))
def FT : Prop := ForAllGroupsAndSublayers fun p _ Q _ _ _ G U₀ U => ∀ O (h : IsOpenAbelianQuotient O U) (Y : ∀ U : Subgroup Q, Fa p U) m (S : Set (Pt p U)) (Ψ : Pt p (U × U)), IsPersistentOfRank G U₀ Y m → A2 G U₀ (Y U) → IsPrimeDivisorOfDisc S ∨ S = Set.univ → IsGenericPointOf {Ψ | Ψ.comp (.inl _ _) ∈ S} Ψ →
  HoldsForDeepGroups p G O fun N => ∀ ψ χ, ψ = (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h.2.1) → χ = (Ψ.comp (.inr _ _)).comp (Subgroup.inclusion h.2.1) → TensorHasNoCommonConstituent N ψ χ (Y O χ)
def ForAllLayersAndFamilyPairs (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ : Subgroup Q) (_ _ : ∀ U : Subgroup Q, Fa p U), Prop) : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun p _ Q _ _ G U₀ Y _ =>
  ∀ (M : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ M n → (∀ U ≤ U₀, IsOpen (U : Set Q) → A2 G U₀ (Y U) ∧ HoldsOffThinSet fun ψ => M U ψ ⊓ pp (M U) ψ = TwistedCoboundaries ψ) → M = Y ∨ HoldsOffThinSet (fun ψ => Y U₀ ψ = ContinuousTwistedCocycles ψ) → ∀ U ≤ U₀, IsOpen (U : Set Q) → T p Q G U Y M)
def JumpDivisorsFiniteContainPolar : Prop := ForAllLayersAndFamilyPairs fun _ _ _ _ _ G U Y M => (JumpDivisors G (Y U)).Finite ∧ ProjectorPolarDivisors (M U) ⊆ JumpDivisors G (Y U)
def JumpDivisorsLayerProperty : Prop := ForAllLayersAndFamilyPairs fun _ _ _ _ _ G U Y _ => J2 U fun U => JumpDivisors G (Y U)
def PolarDivisorsLayerProperty : Prop := ForAllLayersAndFamilyPairs fun _ _ _ _ _ _ U _ M => J4 U fun U => ProjectorPolarDivisors (M U)
def ProjectorPolarDivisorsCondition : Prop := ForAllLayersAndFamilyPairs fun _ _ _ _ _ _ U _ M => J5 U fun U => ProjectorPolarDivisors (M U)
def ForAllLayersUnderHypothesis (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q], Subgroup (MulAut Q) → Subgroup Q → Prop) : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => (∀ U ≤ U₀, IsOpen (U : Set Q) → A2 (p := p) (U := U) G U₀ ContinuousTwistedCocycles) → T p Q G U₀
def I1 : Prop := ForAllLayersUnderHypothesis fun p _ Q _ _ G U₀ => ∀ U ≤ U₀, IsOpen (U : Set Q) → (∀ I I' : Fa p U, IsIdealFamily G I → IsIdealFamily G I' → IsIdealFamily G (pp I) ∧ IsIdealFamily G (sat (I ⊔ I')) ∧ IsIdealFamily G (sat (I ⊓ I'))) ∧ {I : Fa p U | Minimal (fun I => IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries) I}.Finite
def I2 : Prop := ForAllLayersUnderHypothesis fun p _ _ _ _ G U₀ => ∀ U ≤ U₀, ∀ O (h : IsOpenAbelianQuotient O U) (I : Fa p O), IsIdealFamily G I → (∀ k : O →* O, ⇑k ∈ rs (U.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k)) →
  ∃ I' : Fa p U, IsIdealFamily G I' ∧ HoldsOffThinSet fun ψ => ∀ ω, ω = ψ.comp (Subgroup.inclusion h.2.1) → TwistedCoboundaries ω ⊔ up h.2.1 I' ψ = I ω ∧ HoldsOffThinSet fun χ => Module.finrank ℂ_[p] (I χ) = Module.finrank ℂ_[p] (I ω)
def I3 : Prop := ForAllLayersUnderHypothesis fun p _ Q _ _ G U₀ => (∀ O ≤ U₀, IsOpenCharacteristicSubgroup O → ∃ I : Fa p O, IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries ∧ I ≠ sat ContinuousTwistedCocycles ∧ ∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k)) →
  ∃ U₁ ≤ U₀, ∃ (M : ∀ U : Subgroup Q, Fa p U) (m : ℕ), IsOpenCharacteristicSubgroup U₁ ∧ IsPersistentOfRank G U₁ M m ∧ m ≠ 0 ∧ ¬ HoldsOffThinSet fun ψ => M U₁ ψ = ContinuousTwistedCocycles ψ
def DirectionsLeaveNoGradedPart {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U O : Subgroup Q} (h : O ≤ U) (K : Subgroup (MulAut Q)) (n : ℕ) : Prop := ∃ (T : Finset (Pt p U)) (v : Pt p U → U → ℂ_[p]) (A : Fa p U) (r : Pt p U → Pt p O),
  (∀ ψ, r ψ = ψ.comp (Subgroup.inclusion h)) ∧ (∀ ψ ∈ T, ψ ∈ FiniteOrderCharacters₂ p U ∧ ψ ^ p ^ n = 1 ∧ IsLeast {W | IsStableCocycleSubmodule (rs K U) ψ W ∧ v ψ ∈ W} (A ψ) ∧ (∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → ¬ yk (rs K U) ψ S ≤ S') ∧ (∀ ψ' ∈ T, ψ' ≠ ψ → OnlyTrivialCommonConstituent (rs K U) ψ ψ') ∧
    ∀ ζ, r ζ = 1 → HoldsOffThinSet fun χ => OnlyTrivialCommonConstituent (rs K U) χ (χ * ψ * ζ)) ∧ HoldsOffThinSet fun χ => ∀ L : Fa p O, (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → IsStableCocycleSubmodule (rs K O) (r (χ * ζ)) (L (r (χ * ζ))) ∧ ∀ ψ ∈ T, HasInvariantPrimitives (rs K O) (r ψ) (r (χ * ζ))
      ((A ψ).map (LinearMap.funLeft _ _ (Subgroup.inclusion h))) (TwistedCoboundaries (r (χ * ζ))) (L (r (χ * ζ))) (L (r (ψ * (χ * ζ))))) → (∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L (r (χ * ζ)) = TwistedCoboundaries (r (χ * ζ))) ∨ ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → L (r (χ * ζ)) = ContinuousTwistedCocycles (r (χ * ζ))
def A7 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ : Subgroup Q), Prop → Prop) : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U => ∀ O (h : O ≤ U), (∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f y = 0) →
  A2 (p := p) (U := U) G U ContinuousTwistedCocycles → T p Q G U (∀ O' d, IsOpenCharacteristicSubgroup O' → ∃ O'' ≤ O', ∃ d' ≥ d, ∃ n ≠ 0, IsOpenCharacteristicSubgroup O'' ∧ DirectionsLeaveNoGradedPart (p := p) h (dr (HomologyTrivialStabilizer p G O'') d') n)
def G7 : Prop := A7 fun p _ _ _ _ G U c => LiesInFrattiniSubgroup p U → (∀ I : Fa p U, IsIdealFamily G I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ) → c
def G8 : Prop := A7 fun p _ _ _ _ G U c => c → ∃ O ≤ U, IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (cs G) O
def OfH : Prop := BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ GenericSplittingDichotomy ∧ StableFamilyInclusion → NoIdempotentAtTrivialCharacter ∧ SplittingsReadOnFiniteRegularForms ∧ PolarDivisorsLayerProperty ∧ G8 ∧ (L3 → FT) ∧ (CyclicCoveringFixedClasses → DescentAlongLayers → TranslateCount) ∧ (SplittingsReadOnFiniteRegularForms → FT → G7 ∧ I1 ∧ (I1 → I2) ∧ (P1 → JumpDivisorsFiniteContainPolar ∧ JumpDivisorsLayerProperty)) ∧ (LogarithmsOnPolynomialFunctions → DerivedLengthBounded → StableDivisorDichotomy → P1 → P2 → TracesOfConstantDeformations → JumpDivisorsFiniteContainPolar → ProjectorPolarDivisorsCondition) ∧
  (TranslateCount → NoIdempotentAtTrivialCharacter → JumpDivisorsFiniteContainPolar → JumpDivisorsLayerProperty → PolarDivisorsLayerProperty → ProjectorPolarDivisorsCondition → NoOrthogonalSplitting) ∧ (RanksWithAlgebraicConstants → I1 → I2 → I3) ∧ (I1 → I2 → I3 → NoIsotropicMovingPart → NoOrthogonalSplitting → H6) ∧ (G7 → G8 → H7)
end ProPGrothendieck.VirtuallySolubleAction
