import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ProcyclicSubgroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.FixingSubgroups

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.F
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles Module Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G X D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [AddCommGroup D] [Module ℤ_[p] D] (ρ : G →* End ℤ_[p] D) (V : Subgroup G) (h : G)
def IsSmoothTorsionLatticeAction : Prop := IsClosed (V : Set G) ∧ h ∈ Subgroup.normalizer (V : Set G) ∧ (∃ (b : ℕ) (α : G → Fin b → ℤ_[p]) (u : ℤ_[p]), (p : ℤ_[p]) ^ 2 ∣ u - 1 ∧ ContinuousOn α V ∧
    ∀ x ∈ V, α (h * x * h⁻¹) = u • α x ∧ (α x = 0 → ρ x = 1) ∧ ∀ y ∈ V, α (x * y) = α x + α y) ∧
  (∀ v, IsOpen {x : V | ρ x v = v} ∧ ∃ k, p ^ k • v = 0 ∧ ρ (h ^ p ^ k) v = v) ∧ {v | p • v = 0 ∧ ρ h v = v ∧ ∀ x ∈ V, ρ x v = v}.Finite
def IsStableSubmodule₁₄ (A : Submodule ℤ_[p] D) : Prop := ∀ v ∈ A, ρ h v ∈ A ∧ ∀ x ∈ V, ρ x v ∈ A
def IsFixedModulo (A : Submodule ℤ_[p] D) (v : D) : Prop := ∀ x ∈ V, ρ x v - v ∈ A
variable (p) (R : Type) [AddCommGroup R] [Module ℤ_[p] R] [TopologicalSpace R] in
def ContinuousAdditiveMaps : Submodule ℤ_[p] (V → R) := Submodule.span _ {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
def IsConjugationOperator {R : Type} [AddCommGroup R] [Module ℤ_[p] R] {A : Submodule ℤ_[p] (V → R)} (T : End ℤ_[p] A) : Prop := ∀ f (x y : V), y.1 = h * x * h⁻¹ → (T f).1 x = f.1 y
variable (χ : G →* ℤ_[p]ˣ) (S : Set X)
def HasLocallyCoboundaryMeasureCocycle : Prop := ∃ (δ : G → PadicMeasures p (G ⧸ V)) (μ : X → PadicMeasures p (G ⧸ V)), (∀ f, Continuous (δ · f)) ∧ (∃ u ∈ χ.ker, δ u 1 ≠ 0) ∧ ∀ w ∈ S, ∀ f, ((∀ y, ‖f y‖ ≤ 1) → ‖μ w f‖ ≤ 1) ∧ ∀ u, μ (u • w) f = (χ u : ℤ_[p]) * μ w (f.comp (tr u)) - δ u f
def PolynomialKillsSplitCharacters : Prop := ∀ W : OpenNormalSubgroup G, ∀ γ ∈ W, χ γ ≠ 1 → ∀ T : End ℤ_[p] (@ContinuousAdditiveMaps p _ G _ _ (W.toSubgroup ⊓ χ.ker) (B.PadicQuotientModule p) _ _ ⊥), IsConjugationOperator _ γ T →
  ∃ q : ℤ_[p][X], q ≠ 0 ∧ ∀ f, (∀ w ∈ S, ∀ x, x.1 • w = w → f.1 x = 0) → aeval T q f = 0
def CharactersCutOffOutside (A : Set X) : Prop := ∀ W₀ : OpenNormalSubgroup G, ∃ W ≤ W₀, ∃ γ ∈ W, χ γ ≠ 1 ∧ (∀ u ∈ W, u • A = A) ∧ ∃ (T Θ : End ℤ_[p] (ContinuousAdditiveMaps p (W.toSubgroup ⊓ χ.ker) ℤ_[p])) (q : ℤ_[p][X]), IsConjugationOperator _ γ T ∧ q ≠ 0 ∧ Commute T Θ ∧
  ∀ f, ∀ w ∈ S, ∀ x, x.1 • w = w → (w ∈ A → (Θ f).1 x = (aeval T q f).1 x) ∧ (w ∉ A → (Θ f).1 x = 0)
end
def ForallModuleActions (T : ∀ (p : ℕ) [Fact p.Prime] (G D : Type) [Group G] [AddCommGroup D] [Module ℤ_[p] D], (G →* End ℤ_[p] D) → Subgroup G → G → Prop) : Prop :=
  ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (D : Type) [AddCommGroup D] [Module ℤ_[p] D] (ρ : G →* End ℤ_[p] D) V h, IsSmoothTorsionLatticeAction ρ V h → T p G D ρ V h
def StableSubmodulesDescendingChain : Prop := ForallModuleActions fun _ _ _ _ _ _ _ ρ V h => WellFoundedLT {A // IsStableSubmodule₁₄ ρ V h A}
def H1 : Prop := ForallModuleActions fun p _ _ _ _ _ _ ρ V h => ∀ A C, IsStableSubmodule₁₄ ρ V h A → IsStableSubmodule₁₄ ρ V h C → C ≤ A → ∀ q₀ : ℤ_[p][X], q₀ ≠ 0 → (∀ v ∈ A, IsFixedModulo ρ V C v → aeval (ρ h) q₀ v ∈ C) →
  ∃ q : ℤ_[p][X], q ≠ 0 ∧ ∀ v, IsFixedModulo ρ V A v → ∃ a ∈ A, IsFixedModulo ρ V C (aeval (ρ h) q v - a)
def ConjugationOperatorStatement : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (S : Set X) (χ : G →* ℤ_[p]ˣ) (Z : Subgroup G) (c : Multiplicative ℤ_[p] →ₜ* G), Continuous χ → S.Nonempty → (∀ u : G, u • S = S) → IsClosed (Z : Set G) →
  (∀ t, c t ∈ Z ∧ ∀ z ∈ Z, Commute z (c t)) → (∃ t, χ (c t) ≠ 1) → (∀ U : OpenSubgroup G, (ContinuousCharactersModN p U).Finite) → PolynomialKillsSplitCharacters χ S → HasLocallyCoboundaryMeasureCocycle Z χ S → ∃ A, A ⊂ S ∧ A.Nonempty ∧ CharactersCutOffOutside χ S A
section
variable (p m : ℕ) {K M : Type} [Field K] [NumberField K] [Field M] [Algebra K M] (Z : Subgroup (M ≃ₐ[K] M))
def HasUnitsWithNonPowerNorms : Prop := ∃ k, ∀ (F : IntermediateField K M) [NumberField F] s, Z ≤ F.fixingSubgroup → ∃ ε : (𝓞 F)ˣ, (m : 𝓞 F) ^ s ∣ (ε : 𝓞 F) - 1 ∧ ∀ ζ θ : K, IsOfFinOrder ζ → Algebra.norm K ((ε : 𝓞 F) : F) ≠ ζ * θ ^ p ^ k
end
def LA : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ [NumberField K] (Z : Subgroup (M ≃ₐ[K] M)), (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ φ ∈ ContinuousCharactersModN p _, ∀ l ∈ ContinuousCharactersModN p _, ∀ g ∈ Z, ∀ h ∈ Z, Commute g h → φ h ≠ 1 → φ g = 1 → l g ≠ 1 → HasUnitsWithNonPowerNorms p m Z
def MeasureCocycleExists : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ [NumberField K] (Z : Subgroup (M ≃ₐ[K] M)), (∃ ζ : K, IsPrimitiveRoot ζ p) → IsClosed (Z : Set (M ≃ₐ[K] M)) → HasUnitsWithNonPowerNorms p m Z → HasLocallyCoboundaryMeasureCocycle Z (cy p K M) {x : Ideal (𝓞 M) | IsPlaceOver₃ p x}
def FiniteCharactersAndSplitKilled : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => (∀ U : OpenSubgroup (M ≃ₐ[K] M), (ContinuousCharactersModN p U).Finite) ∧ PolynomialKillsSplitCharacters (cy p K M) {x : Ideal (𝓞 M) | IsPlaceOver₃ p x}
def G0 : Prop := NumberFieldCase₂.ForallWeightData fun p _ Ω _ _ Φ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ H, NumberFieldCase₂.IsCharacterClosedSubgroup p H → ∃ V₀ ≥ H, IsOpen (V₀ : Set (NumberFieldCase₂.RatGaloisGroup Ω)) ∧ ∀ V ≤ V₀, IsOpen (V : Set (NumberFieldCase₂.RatGaloisGroup Ω)) → ∀ [Fintype (NumberFieldCase₂.RatGaloisGroup Ω ⧸ V)] [DecidableEq (NumberFieldCase₂.RatGaloisGroup Ω ⧸ V)] (a : NumberFieldCase₂.RatGaloisGroup Ω ⧸ V → ℚ),
  (∀ d ∈ Φ.D, ∀ x, a (d • x) = a x) → Φ.PreservesUnitAnnihilators (NumberFieldCase₂.qt V) (NumberFieldCase₂.qt V) (Matrix.diagonal a) → ∀ x y, a x = a y
def NoProperCutOffPlaceSet : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ A, A ⊂ {x : Ideal (𝓞 M) | IsPlaceOver₃ p x} → A.Nonempty → ¬ CharactersCutOffOutside (cy p K M) {x : Ideal (𝓞 M) | IsPlaceOver₃ p x} A
def ProcyclicImplications : Prop := ClosedFieldProperties → LocalPowersAndCharacters → ReciprocityAllExponents → IdealsRepresentElements → CyclotomicKernelTransfer → B.KummerRootsAndCocycles → LA ∧ MeasureCocycleExists ∧ (StableSubmodulesDescendingChain → H1 ∧ FiniteCharactersAndSplitKilled) ∧ (StableSubmodulesDescendingChain → H1 → ConjugationOperatorStatement) ∧ (NumberFieldCase₂.ClosedSubgroupCharacterExists → NumberFieldCase₂.MonomialRepresentations₂ → NumberFieldCase₂.BB → NumberFieldCase₂.RankPairStatement → NumberFieldCase₂.OpenKernelAndEquivariantMaps → G0) ∧ (NumberFieldCase₂.WeightDataExists → NumberFieldCase₂.HS → NumberFieldCase₂.OpenKernelAndEquivariantMaps → NumberFieldCase₂.LocalImageEqAnnihilator → NumberFieldCase₂.T0 → G0 → NoProperCutOffPlaceSet) ∧
  (ConjugationOperatorStatement → LA → MeasureCocycleExists → FiniteCharactersAndSplitKilled → NoProperCutOffPlaceSet → Z2) ∧ (Z2 → CommutingProPIsProcyclic)
end ProPGrothendieck.RestrictedRamification.F
