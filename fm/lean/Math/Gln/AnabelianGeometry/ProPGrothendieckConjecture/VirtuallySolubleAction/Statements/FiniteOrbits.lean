import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statement

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V]
abbrev Pt : Type := V →* ℂ_[p]
def BoundedCharacterFunctions : Submodule (PadicAlgCl p) (Pt p V → ℂ_[p]) := Submodule.span _ {φ | ∃ a : ℕ → V →₀ ℤ, ∀ ψ : Pt p V, Continuous ψ → Filter.Tendsto (fun n => (a n).sum fun y c => c * ψ y) Filter.atTop (nhds (φ ψ))}
abbrev Fa : Type := Pt p V → Submodule ℂ_[p] (V → ℂ_[p])
variable {p V}
def HoldsOffThinSubset (S : Set (Pt p V)) (R : Pt p V → Prop) : Prop := ∃ φ ∈ BoundedCharacterFunctions p V, (∃ ψ ∈ S, Continuous ψ ∧ φ ψ ≠ 0) ∧ ∀ ψ ∈ S, Continuous ψ → φ ψ ≠ 0 → R ψ
abbrev HoldsOffThinSet : (Pt p V → Prop) → Prop := HoldsOffThinSubset Set.univ
def IsGenericPointOf (S : Set (Pt p V)) (ψ : Pt p V) : Prop := ψ ∈ S ∧ Continuous ψ ∧ ∀ R, HoldsOffThinSubset S R → R ψ
def IsPrimeDivisorOfDisc (S : Set (Pt p V)) : Prop := (∃ φ ∈ BoundedCharacterFunctions p V, S = {ψ : Pt p V | Continuous ψ ∧ φ ψ = 0}) ∧ S.Nonempty ∧ HoldsOffThinSet (· ∉ S) ∧ ∀ a ∈ BoundedCharacterFunctions p V, ∀ b ∈ BoundedCharacterFunctions p V, (∀ ψ ∈ S, a ψ * b ψ = 0) → (∀ ψ ∈ S, a ψ = 0) ∨ ∀ ψ ∈ S, b ψ = 0
abbrev HoldsAtGeneralFiniteOrderPoints : (Pt p V → Prop) → Prop := HoldsOffFinitelyManyWalls {y | ∀ l : V →* Multiplicative ℤ_[p], Continuous l → l y = 1} 1
def sat (M : Fa p V) : Fa p V := fun ψ => TwistedCoboundaries ψ ⊔ Submodule.span _ {c | ∃ s : Pt p V → V → ℂ_[p], (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ (∀ χ : Pt p V, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet (fun χ => s χ ∈ M χ) ∧ c = s ψ}
def IsCupProductPrimitive₂ (ψ χ : Pt p V) (v c b : V → ℂ_[p]) : Prop := Continuous b ∧ ∀ x y, b (x * y) = b x + ψ x * χ x * b y + v x * χ x * c y
def pq (ψ : Pt p V) (W : Submodule ℂ_[p] (V → ℂ_[p])) : Submodule ℂ_[p] (V → ℂ_[p]) := Submodule.span _ {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∀ v ∈ W, ∀ χ : Pt p V, χ * ψ = 1 → ∃ b, IsCupProductPrimitive₂ χ ψ v c b}
def pp (M : Fa p V) : Fa p V := sat fun ψ => ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (M χ)
variable (N : Set (V → V))
def IsStableCocycleSubmodule (ψ : Pt p V) (W : Submodule ℂ_[p] (V → ℂ_[p])) : Prop := TwistedCoboundaries ψ ≤ W ∧ W ≤ ContinuousTwistedCocycles ψ ∧ ∀ k ∈ N, ∀ c ∈ W, c ∘ k ∈ W
def yk (ψ : Pt p V) (W : Submodule ℂ_[p] (V → ℂ_[p])) : Submodule ℂ_[p] (V → ℂ_[p]) := TwistedCoboundaries ψ ⊔ Submodule.span _ {d | ∃ k ∈ N, ∃ c ∈ W, d = c ∘ k - c}
def HasInvariantPrimitives (ψ χ : Pt p V) (A C' C D : Submodule ℂ_[p] (V → ℂ_[p])) : Prop := ∃ S : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ v ∈ A, ∀ c ∈ C, IsCupProductPrimitive₂ ψ χ v c (S v c) ∧
  (v = ⇑ψ - 1 → ψ ≠ 1 → S v c + c ∈ TwistedCoboundaries (ψ * χ)) ∧ (c = ⇑χ - 1 → S v c - v * χ ∈ TwistedCoboundaries (ψ * χ)) ∧ ∀ k ∈ N, S (v ∘ k) (c ∘ k) - S v c ∘ k ∈ D ⊓ if c ∈ C' then TwistedCoboundaries (ψ * χ) else ⊤
def IsSimpleStep₃ (ψ : Pt p V) (S' S : Submodule ℂ_[p] (V → ℂ_[p])) : Prop := IsStableCocycleSubmodule N ψ S' ∧ IsStableCocycleSubmodule N ψ S ∧ S' < S ∧ ∀ T, IsStableCocycleSubmodule N ψ T → S' < T → T ≤ S → T = S
def an (S' S : Submodule ℂ_[p] (V → ℂ_[p])) : Set ((V → V) →₀ ℂ_[p]) := {b | ↑b.support ⊆ N ∧ ∀ c ∈ S, (b.sum fun k a => a • c ∘ k) ∈ S'}
def Kw (ψ : Pt p V) (S' S : Submodule ℂ_[p] (V → ℂ_[p])) (l : V → ℂ_[p]) : Prop := ∀ (θ : V →* DualNumber ℂ_[p]) (A : (V → V) → _) (b b' : (V → V) →₀ ℂ_[p]), (∀ y, θ y = ⟨ψ y, ψ y * l y⟩) → (∀ k ∈ N, IsActionOnCohomology θ k (A k)) →
  ↑b.support ∪ ↑b'.support ⊆ N → (∀ T' T, IsSimpleStep₃ N ψ T' T → an N T' T ≠ an N S' S → b ∈ an N T' T ∧ b' ∈ an N T' T) → (b.sum fun k a => b'.sum fun k' a' => a * a' * (LinearMap.trace _ _ (A k * A k')).snd) = 0
def TracesInvariantUnderHull (l : V → ℂ_[p]) : Prop := ∀ k ∈ N, ∀ (ψ s : Pt p V) A B, Continuous ψ → Continuous s → ψ ≠ 1 → ψ * s ≠ 1 → (∀ y, l y = 0 → s y = 1) → IsActionOnCohomology ψ k A → IsActionOnCohomology (ψ * s) k B → LinearMap.trace _ _ A = LinearMap.trace _ _ B
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q))
def rs (U : Subgroup Q) : Set (U → U) := {k' | ∃ k ∈ G, ∀ y, (k' y : Q) = k y}
variable (p) in
def HoldsForDeepGroups (U : Subgroup Q) (R : Set (U → U) → Prop) : Prop := ∃ O d, IsOpenCharacteristicSubgroup O ∧ ∀ O' ≤ O, ∀ d' ≥ d, IsOpenCharacteristicSubgroup O' → R (rs (dr (HomologyTrivialStabilizer p G O') d') U)
variable {U : Subgroup Q}
def IsRationalStableFamily (M : Fa p U) : Prop := sat M = M ∧ HoldsForDeepGroups p G U fun N => ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)
def SplitsOffThinSet (A C' C D : Fa p U) : Prop := HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (A ψ) (C' χ) (C χ) (D (ψ * χ))
def Tm (M : Fa p U) : Prop := HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (M ψ) = M ψ
variable (U₀ : Subgroup Q)
def R2' (N : Set (U → U)) (ψ : Pt p U) (S' S : Submodule ℂ_[p] (U → ℂ_[p])) : Prop := ∃ l m : Q → ℂ_[p], IsZeroExtendedHom U₀ l ∧ IsZeroExtendedHom U₀ m ∧ ∀ a b : ℂ_[p], Kw N ψ S' S ((a • l + b • m) ∘ (↑)) → a = 0 ∧ b = 0
def HoldsForSimpleQuotients (M : Fa p U) : Prop := HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => ∀ S', IsSimpleStep₃ N ψ S' (M ψ) → R2' U₀ N ψ S' (M ψ)
def A2 (M : Fa p U) : Prop := HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ M ψ, IsSimpleStep₃ N ψ S' S → R2' U₀ N ψ S' S
def N2 (M : Fa p U) : Prop := HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => ∀ S' S, M ψ ≤ S' → IsSimpleStep₃ N ψ S' S → ¬ R2' U N ψ S' S
def IsOpenAbelianQuotient (O U : Subgroup Q) : Prop := IsOpen (O : Set Q) ∧ O ≤ U ∧ ⁅U, U⁆ ≤ O
def up {O : Subgroup Q} (h : O ≤ U) (M : Fa p U) (ψ : Pt p U) : Submodule ℂ_[p] (O → ℂ_[p]) := ⨆ ζ : Pt p U, ⨆ _ : ζ.comp (Subgroup.inclusion h) = 1, (M (ψ * ζ)).map (LinearMap.funLeft _ _ (Subgroup.inclusion h))
variable (M : ∀ U : Subgroup Q, Fa p U)
def IsNaturalFamily (P : Subgroup (MulAut Q)) : Prop := ∀ U ≤ U₀, IsOpen (U : Set Q) → ∀ k : U →* U, ⇑k ∈ rs P U → ∀ ψ : Pt p U, Continuous ψ → ∀ c ∈ M U ψ, c ∘ k ∈ M U (ψ.comp k)
def IsRisingFamily : Prop := IsNaturalFamily U₀ M (U₀.map MulAut.conj) ∧ ∀ U ≤ U₀, IsOpen (U : Set Q) → IsRationalStableFamily G (M U) ∧ ∀ O (h : IsOpenAbelianQuotient O U), HoldsOffThinSet fun ψ => up h.2.1 (M U) ψ ≤ M O (ψ.comp (Subgroup.inclusion h.2.1))
def IsPersistentOfRank (m : ℕ) : Prop := IsRisingFamily G U₀ M ∧ ∀ U ≤ U₀, IsOpen (U : Set Q) → HoldsOffThinSet fun ψ => Module.finrank ℂ_[p] (M U ψ) = m * U.relIndex U₀ + 1
def IsCommutatorFamily : Prop := ∀ U ≤ U₀, IsOpen (U : Set Q) → Tm G (M U) ∧ HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) = M U ψ
def IsIdealFamily (I : Fa p U) : Prop := IsRationalStableFamily G I ∧ SplitsOffThinSet G ContinuousTwistedCocycles TwistedCoboundaries I I
def LargestSplitPart (Y : Fa p U) (ψ : Pt p U) : Submodule ℂ_[p] (U → ℂ_[p]) := sSup {A | HoldsForDeepGroups p G U fun N => IsStableCocycleSubmodule N ψ A ∧ HoldsOffThinSubset {Ψ : Pt p (U × U) | Ψ.comp (.inl _ _) = ψ} fun Ψ => ∀ χ, χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ A (Y χ) (Y χ) ⊤}
end
def ForAllGroupsAndCharacteristicLayers (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Subgroup Q → Prop) : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ U₀, MulAut.conj.range ≤ G → IsOpenCharacteristicSubgroup U₀ → T p Q G U₀
def ForAllGroupsAndSublayers (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Subgroup Q → Subgroup Q → Prop) : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => ∀ U ≤ U₀, IsOpen (U : Set Q) → T p Q G U₀ U
def ForAllNormalisersWithoutFiniteOrbit (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Subgroup Q → Prop) : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => ∀ P, G ≤ P → (∀ k ∈ P, Continuous k) →
  P ≤ Subgroup.normalizer (G : Set _) → (∀ x, ¬ HoldsForPowersOnAllLayers p P x) → T p Q G U₀
def H3 : Prop := ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => ∃ U₁ ≤ U₀, ∃ (Y : ∀ U : Subgroup Q, Fa p U) (m : ℕ), IsOpenCharacteristicSubgroup U₁ ∧ IsPersistentOfRank G U₁ Y m ∧ IsCommutatorFamily G U₁ Y ∧ ∀ U ≤ U₁, IsOpen (U : Set Q) → HoldsForSimpleQuotients G U₁ (Y U)
def H2 : Prop := ForAllNormalisersWithoutFiniteOrbit fun p _ Q _ _ _ G U₀ => ∀ Y : ∀ U : Subgroup Q, Fa p U, IsPersistentOfRank G U₀ Y 0 → IsCommutatorFamily G U₀ Y → IsVirtuallySolubleOn G {l : Q → ℂ_[p] | IsZeroExtendedHom U₀ l}
def AY' (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ : Subgroup Q), (∀ U : Subgroup Q, Fa p U) → ℕ → Prop) (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] (G : Subgroup (MulAut Q)) (U₀ : Subgroup Q) : Prop := ∀ Y m, IsPersistentOfRank G U₀ Y m → IsCommutatorFamily G U₀ Y → (∀ U ≤ U₀, IsOpen (U : Set Q) → HoldsForSimpleQuotients G U₀ (Y U)) → T p Q G U₀ Y m
def H4 : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun p _ Q _ _ G U₀ Y _ => ∀ (X : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ X n → (∀ U ≤ U₀, IsOpen (U : Set Q) → X U ≤ Y U ⊓ pp (Y U)) → n = 0)
def NoIsotropicMovingPart : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun p _ Q _ _ G U₀ _ _ => ∀ (X : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ X n → (∀ U ≤ U₀, IsOpen (U : Set Q) → HoldsForSimpleQuotients G U₀ (X U) ∧ X U ≤ pp (X U)) → n = 0)
def H4' : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun _ _ Q _ _ G U₀ Y _ => ∃ U₁ ≤ U₀, IsOpenCharacteristicSubgroup U₁ ∧ ∀ U ≤ U₁, IsOpen (U : Set Q) → A2 G U₁ (Y U) ∧ HoldsOffThinSet fun ψ => Y U ψ ⊓ pp (Y U) ψ = TwistedCoboundaries ψ)
def NoOrthogonalSplitting : Prop := ForAllNormalisersWithoutFiniteOrbit (AY' fun p _ Q _ _ G U₀ Y _ => ∀ (M : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ M n → (∀ U ≤ U₀, IsOpen (U : Set Q) → A2 G U₀ (Y U) ∧ HoldsOffThinSet fun ψ => M U ψ ⊓ pp (M U) ψ = TwistedCoboundaries ψ) →
  M = Y ∨ HoldsOffThinSet (fun ψ => Y U₀ ψ = ContinuousTwistedCocycles ψ) → n = 0 ∨ HoldsOffThinSet fun ψ => M U₀ ψ = ContinuousTwistedCocycles ψ)
def H6 : Prop := ForAllNormalisersWithoutFiniteOrbit fun p _ Q _ _ _ G U₀ => (∀ U ≤ U₀, IsOpen (U : Set Q) → A2 (p := p) (U := U) G U₀ ContinuousTwistedCocycles) → ∃ U ≤ U₀, IsOpenCharacteristicSubgroup U ∧ LiesInFrattiniSubgroup p U ∧ ∀ I : Fa p U, IsIdealFamily G I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ
def H7 : Prop := ForAllGroupsAndCharacteristicLayers fun p _ _ _ _ _ G U => A2 (p := p) (U := U) G U ContinuousTwistedCocycles → LiesInFrattiniSubgroup p U → (∀ I : Fa p U, IsIdealFamily G I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ) → ∃ O ≤ U, IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (cs G) O
def IrreducibleLayersOfNotSoluble : Prop := ForAllNormalisersWithoutFiniteOrbit fun p _ Q _ _ _ G U₀ => ¬ IsVirtuallySolubleOn G {l : Q → ℂ_[p] | IsZeroExtendedHom U₀ l} → IrreducibleOnCofinalLayers p (cs G)
def SolubleNormalSubgroupFinite : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ K ≤ G, MulAut.conj.range ≤ K → G ≤ Subgroup.normalizer (K : Set _) → IrreducibleOnCofinalLayers p (cs G) → (∀ O, IsOpenCharacteristicSubgroup O → IsVirtuallySolubleOn K {l : Q → ℂ_[p] | IsZeroExtendedHom O l}) → MulAut.conj.range.relIndex K ≠ 0
def CurvesHaveNoFiniteOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForAllSurfaceGroupActions₂ p K fun _ _ f s c i => i → c → f ∧ s
def OfF : Prop := (H2 → H3 → H4' → NoOrthogonalSplitting → H6 → H7 → IrreducibleLayersOfNotSoluble) ∧ (SolubleNormalSubgroupFinite → IrreducibleLayersCriterion → CurvesHaveNoFiniteOrbit) ∧ (FiniteOrbitOfAllLayers → IrreducibleLayersOfNotSoluble → SolubleNormalSubgroupFinite → IrreducibleLayersCriterion → CurvesHaveNoFiniteOrbit → SubPadicCurveCriterion) ∧ (IrreducibleLayersCriterion → SurfaceQuotientExamples → CurvesHaveNoFiniteOrbit → MM)
end ProPGrothendieck.VirtuallySolubleAction
