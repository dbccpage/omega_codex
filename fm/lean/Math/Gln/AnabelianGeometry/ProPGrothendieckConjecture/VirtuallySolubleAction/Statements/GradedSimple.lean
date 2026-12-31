import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
def SimpleOfSimpleForPthPowerGrading : Prop := ∀ (p : ℕ) [Fact p.Prime] (C Γ V : Type) [Field C] [IsAlgClosed C] [CharZero C] [CommGroup Γ] [Finite Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (τ : Γ →* End C V) (A : Subalgebra C (End C V)), IsPGroup p Γ →
  (∀ g, ∀ a ∈ A, τ g * a * τ g⁻¹ ∈ A) → (∀ W : Submodule C V, (∀ x ∈ W, (∀ a ∈ A, a x ∈ W) ∧ ∀ g, τ (g ^ p) x ∈ W) → W = ⊥ ∨ W = ⊤) → A = ⊤
def X8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (C Γ K V I : Type) [Field C] [IsAlgClosed C] [CharZero C] [CommGroup Γ] [Finite Γ] [Group K] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Fintype I] (A : I → Type) [∀ i, AddCommGroup (A i)]
  [∀ i, Module C (A i)] (M : Subgroup K) [M.Normal] (τ : Γ →* End C V) (ρ : K →* End C V) (α : ∀ i, K →* End C (A i)) (ψ : I → Γ →* C) (D : ∀ i, K → A i →ₗ[C] End C V) (v : ∀ i, A i), IsPGroup p Γ →
  (∀ k, (∀ g, Commute (τ g) (ρ k)) ∧ ρ k ∈ Submodule.span C (ρ '' M)) → (∀ i, M ≤ (α i).ker ∧ Submodule.span C (Set.range (α i · (v i))) = ⊤ ∧ (∀ k a, (∀ k', D i (k * k') a = ρ k * D i k' a + D i k (α i k' a) * ρ k') ∧
    ∀ g, τ g * D i k a = ψ i g • D i k a * τ g) ∧ (∃ b : K →₀ C, (b.sum fun _ c => c) = 0 ∧ ∀ j, (b.sum fun k c => c • α j k) = if j = i then 1 else 0) ∧
    ∀ ζ : Γ →* C, ∃ b ∈ Submodule.span C (Set.range ρ), ∀ x, ((∀ g, τ (g ^ p) x = ζ (g ^ p) • x) → b x = x) ∧ ((∀ g, τ (g ^ p) x = (ψ i * ζ) (g ^ p) • x) → b x = 0)) →
  ∀ W₀ : Submodule C V, W₀ ≠ ⊥ → W₀ ≠ ⊤ → (∀ x ∈ W₀, (∀ k ∈ M, ρ k x ∈ W₀) ∧ ∀ b : M →₀ C, (b.sum fun k c => c • ρ k) = 0 → (b.sum fun k c => c • ∑ i, D i k (v i) x) ∈ W₀) →
  ∃ W : Submodule C V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ (∀ x ∈ W, (∀ k, ρ k x ∈ W) ∧ ∀ g, τ (g ^ p) x ∈ W) ∧ ∀ i, ∃ S : A i →ₗ[C] End C V, ∀ a, (∀ g, τ (g ^ p) * S a = ψ i (g ^ p) • S a * τ (g ^ p)) ∧
    ∀ k, ∀ x ∈ W, D i k a x + ρ k (S a x) - S (α i k a) (ρ k x) ∈ W
def J8 : Prop := ForAllGroupsAndCharacteristicLayers fun p _ _ _ _ _ G O => ∀ K ≤ HomologyTrivialStabilizer p G O, ∀ (ψ : Pt p O) (l : O → ℂ_[p]), Continuous ψ → ψ ≠ 1 → l ∈ ContinuousTwistedCocycles (1 : Pt p O) → (∀ W, IsStableCocycleSubmodule (rs K O) ψ W → (∀ b ∈ an (rs K O) (TwistedCoboundaries ψ) (ContinuousTwistedCocycles ψ), ∀ c ∈ W, ∀ s (a : ℂ_[p]), IsCupProductPrimitive₂ 1 ψ l c s →
  (b.sum fun k t => t • c ∘ k) = a • (⇑ψ - 1) → (b.sum fun k t => t • s ∘ k) - a • (l * ψ) ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) → ActsIrreduciblyOnLayer p (cs G) O
def TorsionBasesOffWalls : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ _ _ U => ∃ h, ∀ R : Pt p (Fin h → U) → Prop, HoldsAtGeneralFiniteOrderPoints R → ∀ᶠ n in Filter.atTop, ∃ Ψ ∈ FiniteOrderCharacters₂ p _, R Ψ ∧ Ψ ^ p ^ n = 1 ∧
  ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => Ψ.comp (MonoidHom.mulSingle _ i))
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (N : Set (V → V)) (ψ χ : Pt p V)
def CocyclePairAnnihilator : Set ((V → V) →₀ ℂ_[p]) := {b | b ∈ an N ⊥ (ContinuousTwistedCocycles (ψ * χ)) ∧ ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ x y, (b.sum fun k a => a * (v (k x) * c (k y))) = 0}
def DirectionSteps (v : V → ℂ_[p]) : Set (End ℂ_[p] (V → ℂ_[p])) := {T | ∃ b ∈ CocyclePairAnnihilator N ψ χ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ s, IsCupProductPrimitive₂ ψ χ v c s → T c = b.sum fun k a => a • s ∘ k}
variable {U : Type} [Group U] [TopologicalSpace U] (j : V →* U)
def GenericPathSpace (χ ω : Pt p U) : Submodule ℂ_[p] (End ℂ_[p] (V → ℂ_[p])) := (ContinuousTwistedCocycles (χ.comp j)).compatibleMaps (TwistedCoboundaries (ω.comp j)) ⊔ Submodule.span _ {T | ∃ (k : ℕ) (Ξ : Pt p (Fin (k + 2) → U)) (π δ : ℕ → Pt p U) (t : ℕ → _), IsGenericPointOf Set.univ Ξ ∧ π 0 = χ ∧
  π (k + 3) = ω ∧ (∀ i, π (i.1 + 1) = Ξ.comp (MonoidHom.mulSingle _ i)) ∧ (∀ i < k + 3, π (i + 1) = δ i * π i ∧ ∃ v ∈ ContinuousTwistedCocycles (δ i), t i ∈ DirectionSteps N ((δ i).comp j) ((π i).comp j) (v ∘ j)) ∧ T = ((List.range (k + 3)).map t).reverse.prod}
end
def A8 (T : ∀ (p : ℕ) [Fact p.Prime] (U O : Type) [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O], (O →* U) → Set (U → U) → Set (O → O) → (_ _ : Prop) → Prop) : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U => ∀ O (h : O ≤ U),
  (∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f y = 0) → A2 (p := p) (U := U) G U ContinuousTwistedCocycles → ∃ O' d, IsOpenCharacteristicSubgroup O' ∧ ∀ O'' ≤ O', ∀ d' ≥ d, IsOpenCharacteristicSubgroup O'' → T p U O (Subgroup.inclusion h) (rs (dr (HomologyTrivialStabilizer p G O'') d') U) (rs (dr (HomologyTrivialStabilizer p G O'') d') O) (LiesInFrattiniSubgroup p U)
    (∀ I : Fa p U, IsIdealFamily G I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ)
def NoCommonConstituentGeneralPairs : Prop := A8 fun p _ U _ _ _ _ _ _ N _ _ _ => HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → OnlyTrivialCommonConstituent N ψ χ ∧ ∀ S' S, IsSimpleStep₃ N ψ S' S → ¬ yk N ψ S ≤ S'
def BoundedStepsSpanAndReadSplittings : Prop := A8 fun p _ U O _ _ _ _ j _ N _ _ => ∃ (n : ℕ) (x : Fin n → O) (v : Fin n → Pt p U → U → ℂ_[p]) (σ : Fin n → Fin n → Pt p (U × U) → O → ℂ_[p]) (t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])),
  (∀ i, (∀ y, (v i · y) ∈ BoundedCharacterFunctions p U) ∧ (∀ a y, (σ i a · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ c, t i Ψ c = ∑ a, c (x a) • σ i a Ψ) ∧ HoldsOffThinSet fun Ψ => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = (Ψ.comp (.inr _ _)).comp j →
    (∀ i, v i ψ ∈ ContinuousTwistedCocycles ψ ∧ t i Ψ ∈ DirectionSteps N (ψ.comp j) χ (v i ψ ∘ j)) ∧ (∀ w ∈ ContinuousTwistedCocycles ψ, DirectionSteps N (ψ.comp j) χ (w ∘ j) ⊆ ↑((ContinuousTwistedCocycles χ).compatibleMaps ⊥ ⊔ Submodule.span ℂ_[p] (Set.range (t · Ψ)))) ∧
    ∀ C D, IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ.comp j * χ) D → (∀ i, ∀ c ∈ C, t i Ψ c ∈ D) → HasInvariantPrimitives N (ψ.comp j) χ ((ContinuousTwistedCocycles ψ).map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries χ) C D
def PathsCompose : Prop := A8 fun p _ U _ _ _ _ _ j _ N _ _ => ∃ R : Pt p U → Prop, HoldsOffThinSet R ∧ ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ χ' ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R χ' → R ω → ∀ a ∈ GenericPathSpace N j χ' ω, ∀ b ∈ GenericPathSpace N j χ χ', a * b ∈ GenericPathSpace N j χ ω
def PS' : Prop := A8 fun p _ U _ _ _ _ _ j _ N _ s => s → ∃ R : Pt p U → Prop, HoldsOffThinSet R ∧ ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R ω → ∀ ζ : Pt p U, ζ.comp j = 1 → ∀ c ∈ ContinuousTwistedCocycles (χ * ζ), c ∉ TwistedCoboundaries (χ * ζ) → ∀ c' ∈ ContinuousTwistedCocycles (ω * ζ),
  ∃ a ∈ GenericPathSpace N j χ ω, a (c ∘ j) - c' ∘ j ∈ TwistedCoboundaries (ω.comp j)
def LoopsPreserveNoProperSubspace : Prop := A8 fun p _ U _ _ _ _ _ j _ N f s => f → s → HoldsAtGeneralFiniteOrderPoints fun χ : Pt p U => ∀ W, TwistedCoboundaries (χ.comp j) ≤ W → W ≤ ContinuousTwistedCocycles (χ.comp j) → (∀ ζ : Pt p U, ζ.comp j = 1 → ∀ a ∈ GenericPathSpace N j χ (χ * ζ), ∀ c ∈ W, a c ∈ W) → W = TwistedCoboundaries (χ.comp j) ∨ W = ContinuousTwistedCocycles (χ.comp j)
def GradedSimpleImplications : Prop := (SimpleOfSimpleForPthPowerGrading → X8) ∧ (BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ GenericSplittingDichotomy ∧ StableFamilyInclusion → (X8 → J8 → G8) ∧ NoCommonConstituentGeneralPairs ∧ (FT → NoCommonConstituentGeneralPairs → BoundedStepsSpanAndReadSplittings) ∧ (BoundedStepsSpanAndReadSplittings → PathsCompose ∧ PS') ∧ (PathsCompose → PS' → LoopsPreserveNoProperSubspace) ∧ (TorsionBasesOffWalls → NoCommonConstituentGeneralPairs → BoundedStepsSpanAndReadSplittings → LoopsPreserveNoProperSubspace → G7))
end ProPGrothendieck.VirtuallySolubleAction
