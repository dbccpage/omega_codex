import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.LinearCombinations
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.UnramifiedCharacters

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module Submodule

section
variable {l : ℕ} {P G : Type} [AddCommGroup G] [Module (ZMod l) G] {V : P → Type}
  [∀ v, AddCommGroup (V v)] [∀ v, Module (ZMod l) (V v)]
def LocalConditionsSubmodule (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S : Finset P) : Submodule (ZMod l) G :=
  ⨅ (v : P) (_ : v ∉ S), (span (ZMod l) {u v}).comap (r v)
def LocalOrthogonalComplement (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v)) (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S : Finset P) (a : G) :
    Submodule (ZMod l) G := LocalConditionsSubmodule r u S ⊓ ⨅ (v : P) (_ : v ∈ S), LinearMap.ker (B v (r v a) ∘ₗ r v)
end

def r2 {H A : Type} [Group H] (K : Subgroup H) (κ : H → H → A) : K → K → A := fun g h => κ g h

variable (l : ℕ) [Fact l.Prime]

def ProfiniteCohomologyLemma : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ ε ε' : H →* ZMod l, ∀ α ∈ Z1 ⇑ε, ∀ β ∈ Z1 ⇑ε', IsTwistedTwoCocycle (⇑ε * ⇑ε') (cup ⇑ε' α β) ∧ IsTwistedCoboundary (⇑ε * ⇑ε') (cup ⇑ε' α β + cup ⇑ε β α)) ∧
  ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) → (∀ v ∈ ContinuousModPrimeCharacters l K, ∃ b ∈ ContinuousModPrimeCharacters l H, ∀ (ι : H) (n : K), a ι = 1 → n.1 = ι ^ l → b ι = v n) ∧
    ∃ cor : (K → K → ZMod l) →ₗ[ZMod l] (H → H → ZMod l), (∀ κ, (IsTwistedTwoCocycle 1 κ → IsTwistedTwoCocycle 1 (cor κ)) ∧ (IsTwistedCoboundary 1 κ → IsTwistedCoboundary 1 (cor κ))) ∧
      (∀ κ, IsTwistedTwoCocycle 1 κ → IsTwistedCoboundary 1 (cor (r2 K κ))) ∧
      ∀ v b : H → ZMod l, b ∈ ContinuousModPrimeCharacters l H → IsCorestrictionOnKernel l a v b → ∀ y ∈ ContinuousModPrimeCharacters l H, IsTwistedCoboundary 1 (cor (r2 K (cup 1 y v)) - cup 1 y b)

def ProfiniteCochainProperty : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ (ε : H →* ZMod l) (K N : Subgroup H) (κ : H → H → ZMod l) (f : K → ZMod l), IsOpen (K : Set H) → ¬ l ∣ K.index → N.Normal → N ≤ K →
    IsTwistedTwoCocycle ⇑ε κ → IsLocallyConstant f → r2 K κ = dd (fun g : K => ε g) f → (∀ g n : K, n.1 ∈ N → f (g * n) = f g) →
    (∀ g h, ∀ n ∈ N, ∀ n' ∈ N, κ (g * n) (h * n') = κ g h) → (∀ n ∈ N, ε n = 1) →
    ∃ f' : H → ZMod l, IsLocallyConstant f' ∧ IsConstantOnCosets N f' ∧ κ = dd ⇑ε f') ∧
  ∀ κ κ' : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → IsTwistedTwoCocycle 1 κ' → ∃ (n : ℕ) (K : ℕ → Subgroup H), (∀ i, IsOpen (K i : Set H)) ∧ ¬ l ∣ (K 0).index ∧
    (∀ i < n, ∃ a ∈ ContinuousModPrimeCharacters l (K i), a ≠ 0 ∧ K (i + 1) ≤ K i ∧ ∀ g : K i, g.1 ∈ K (i + 1) ↔ a g = 0) ∧
    IsTwistedCoboundary 1 (r2 (K n) κ) ∧ IsTwistedCoboundary 1 (r2 (K n) κ')

def ProfiniteCochainPropertyOddPrime : Prop := l ≠ 2 → ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H], ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) →
  ∀ (B : Submodule (ZMod l) (H → ZMod l)) (M : Submodule (ZMod l) (K → ZMod l)), B ≤ ContinuousModPrimeCharacters l H → M ≤ ContinuousModPrimeCharacters l K → Finite B → Finite M → a ∈ B →
    (∀ v ∈ M, ∀ ι : H, ∃ v' ∈ M, ∀ g g' : K, g'.1 = ι⁻¹ * g.1 * ι → v' g = v g') →
    (∀ b ∈ ContinuousModPrimeCharacters l H, (fun g : K => b g) ∈ M → b ∈ B) →
    finrank (ZMod l) M < finrank (ZMod l) B + (l - 1) * finrank (ZMod l) (span (ZMod l) {b | b ∈ B ∧ IsTwistedCoboundary 1 (cup 1 b a)})

def KummerCocycleDescription : Prop := ∀ (H : Subgroup (HE.GK ℚ)) (ζ : HE.Cl ℚ), IsClosed (H : Set (HE.GK ℚ)) → IsPrimitiveRoot ζ l →
  ∀ χ : H → ZMod l, χ ∈ Z1 (ty l H true) ↔ ∃ δ : HE.Cl ℚ, δ ≠ 0 ∧ ∀ g : H, g.1 δ = ζ ^ (χ g).val * δ

def G2 : Prop := ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ b ∈ ContinuousModPrimeCharacters l H, (IsTwistedCoboundary 1 (cup 1 b a) ↔ ∃ v, IsCorestrictionOnKernel l a v b)

def G3 : Prop := ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) →
  ∀ κ : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → IsTwistedCoboundary 1 (r2 K κ) → ∃ b ∈ ContinuousModPrimeCharacters l H, IsTwistedCoboundary 1 (κ - cup 1 b a)

def Lo : Prop := l ≠ 2 → ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ n : ℕ,
  (∀ K : Subgroup H, IsOpen (K : Set H) → finrank (ZMod l) (ContinuousModPrimeCharacters l K) = 2 + n * K.index) →
  (∃ j : (H → H → ZMod l) →ₗ[ZMod l] ZMod l, DetectsTwoCoboundaries j) ∧ ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) →
    (∃ b ∈ ContinuousModPrimeCharacters l H, ¬ IsTwistedCoboundary 1 (cup 1 a b)) ∧ ∀ κ : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → IsTwistedCoboundary 1 (r2 K κ)

def U0 : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H], ∀ I : Subgroup H, I.Normal → IsClosed (I : Set H) →
  (∀ K : Subgroup H, IsOpen (K : Set H) → I ≤ K → finrank (ZMod l) (span (ZMod l) {α | α ∈ ContinuousModPrimeCharacters l K ∧ ∀ g : K, g.1 ∈ I → α g = 0}) = 1) →
  ∀ κ : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → (∀ g g' h h' : H, g⁻¹ * g' ∈ I → h⁻¹ * h' ∈ I → κ g h = κ g' h') → IsTwistedCoboundary 1 κ

def DecompositionFixedElements : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → ∀ (u : Pf) (y : HE.Cl ℚ), (∀ g : D W u, g.1.1 y = y) →
  (y ≠ 0 → ∃ z : Fx W, u.1.valuation ((z : HE.Cl ℚ) - y) < u.1.valuation ((l : HE.Cl ℚ) ^ 2 * y)) ∧
  (u.1.valuation (y - 1) < u.1.valuation ((l : HE.Cl ℚ) ^ 2) → ∃ δ : HE.Cl ℚ, δ ^ l = y ∧
    u.1.valuation (δ - 1) < u.1.valuation (l : HE.Cl ℚ) ∧ ∀ g : D W u, g.1.1 δ = δ)

def PlaceOverPrimeStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → ∀ (u : Pf) (e : ℕ), (l : 𝓞 (Fx W)) ∈ pu W u.1 ^ e → (l : 𝓞 (Fx W)) ∉ pu W u.1 ^ (e + 1) →
  (powMonoidHom l : (𝓞 (Fx W) ⧸ pu W u.1 ^ (2 * e + 1))ˣ →* (𝓞 (Fx W) ⧸ pu W u.1 ^ (2 * e + 1))ˣ).range.index =
    l ^ (if IsPlaceAwayFromPrime l u.1 then 0 else dg W u) * if CyclotomicTrivialOnDecomposition l W u then l else 1

def LocalCocycleDimension : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → ∀ u : Pf,
  finrank (ZMod l) (Z1 (rs1 W u (ty l W true))) = if IsPlaceAwayFromPrime l u.1 then 2 else 2 + dg W u

def UnramifiedFrobeniusCharExists : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → ∀ u : Pf, ∃ ξ, IsUnramifiedFrobeniusCharacter l W u ξ ∧ ξ ≠ 0 ∧
  ∀ α ∈ ContinuousModPrimeCharacters l (D W u), (∀ g ∈ InertiaInDecomposition W u, α g = 0) → ∃ t : ZMod l, α = t • ξ

def LocalIntegerPlaceStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → ∀ (u : Pf) (y : 𝓞 (Fx W)) (δ : HE.Cl ℚ) (k : ℕ), IsPlaceAwayFromPrime l u.1 →
  δ ^ l = ((y : Fx W) : HE.Cl ℚ) → y ∈ pu W u.1 ^ k → y ∉ pu W u.1 ^ (k + 1) → ((∀ g ∈ InertiaInDecomposition W u, g.1.1 δ = δ) ↔ l ∣ k)

def LargePlaceSetCount : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ S₁ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)), ∀ S ⊇ S₁,
  l * Nat.card (IsDedekindDomain.selmerGroup (R := 𝓞 F) (K := F) (S := (S : Set _)) (n := l)) =
    l ^ (#S + Fintype.card (InfinitePlace F)) * Nat.card (rootsOfUnity l F)

def IsOrbitRepresentativeCover (W : Subgroup (HE.GK ℚ)) (S₁ S : Finset Pf) : Prop :=
  (∀ v ∈ S, ∀ v' ∈ S, SO W v v' → v = v') ∧ ∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ u ∈ S₁ → ¬ IsOffPlaceOrbits W S u
def CocyclesUnramifiedOutside (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : Submodule (ZMod l) (W → ZMod l) :=
  span (ZMod l) {f | f ∈ Z1 (ty l W true) ∧ ∀ u, IsOffPlaceOrbits W S u → ∀ g ∈ InertiaInDecomposition W u, f g = 0}

def GlobalCocycleFiniteSupport : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ χ ∈ Z1 (ty l W true), ∃ S, χ ∈ CocyclesUnramifiedOutside l W S) ∧ ∃ S₁, ∀ S, IsOrbitRepresentativeCover l W S₁ S →
  Finite (CocyclesUnramifiedOutside l W S) ∧ finrank (ZMod l) (CocyclesUnramifiedOutside l W S) = #S + Fintype.card (InfinitePlace (Fx W))

def CharacterPropertyWithRootsOfUnity : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ g : W, om l g.1 = 1) → ∀ a ∈ ContinuousModPrimeCharacters l W, a ≠ 0 → ∃ S₂, ∀ S, IsOrbitRepresentativeCover l W S₂ S → a ∈ CocyclesUnramifiedOutside l W S ∧
  finrank (ZMod l) (CocyclesUnramifiedOutside l W S) + 1 ≤ finrank (ZMod l) (span (ZMod l) {b | b ∈ CocyclesUnramifiedOutside l W S ∧ IsTwistedCoboundary 1 (cup 1 b a)}) + #{v ∈ S | rs1 W v a ≠ 0}

def A1 : Prop := ∀ (P G : Type) [AddCommGroup G] [Module (ZMod l) G] (V : P → Type) [∀ v, AddCommGroup (V v)]
  [∀ v, Module (ZMod l) (V v)] [∀ v, Module.Finite (ZMod l) (V v)] (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v))
  (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S₁ : Finset P), (∀ v, (B v).IsAlt ∧ (B v).Nondegenerate ∧ Nontrivial (V v)) →
  (∀ v ∉ S₁, u v ≠ 0 ∧ finrank (ZMod l) (V v) = 2) →
  (∀ S ⊇ S₁, Module.Finite (ZMod l) (LocalConditionsSubmodule r u S) ∧ 2 * finrank (ZMod l) (LocalConditionsSubmodule r u S) = ∑ v ∈ S, finrank (ZMod l) (V v)) →
  (∀ S ⊇ S₁, ∀ S' ⊇ S, ∀ φ : LocalConditionsSubmodule r u S →ₗ[ZMod l] ZMod l, φ ≠ 0 →
    ∃ v ∉ S', ∃ t : ZMod l, t ≠ 0 ∧ ∀ g : LocalConditionsSubmodule r u S, r v g = (t * φ g) • u v) →
  (∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂, a ∈ LocalConditionsSubmodule r u S ∧
    finrank (ZMod l) (LocalConditionsSubmodule r u S) + 1 ≤ finrank (ZMod l) (LocalOrthogonalComplement B r u S a) + #{v ∈ S | r v a ≠ 0}) →
  (∀ (S : Finset P) (α : ∀ v, V v), ∃ g, ∀ v ∈ S, r v g = α v) ∧
  (∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂,
    finrank (ZMod l) (LocalConditionsSubmodule r u S) + 1 = finrank (ZMod l) (LocalOrthogonalComplement B r u S a) + #{v ∈ S | r v a ≠ 0}) ∧
  ∀ S ⊇ S₁, ∀ a ∈ LocalConditionsSubmodule r u S, ∀ v ∉ S, ∀ b : G, (∀ v', v' ≠ v → B v' (r v' a) (r v' b) = 0) → B v (r v a) (r v b) = 0

def A2 : Prop := ∀ (P G : Type) [AddCommGroup G] [Module (ZMod l) G] (V : P → Type) [∀ v, AddCommGroup (V v)]
  [∀ v, Module (ZMod l) (V v)] [∀ v, Module.Finite (ZMod l) (V v)] (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v))
  (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S₁ : Finset P), (∀ v, (B v).IsAlt ∧ (B v).Nondegenerate ∧ Nontrivial (V v)) →
  (∀ v ∉ S₁, u v ≠ 0 ∧ finrank (ZMod l) (V v) = 2) →
  (∀ S ⊇ S₁, Module.Finite (ZMod l) (LocalConditionsSubmodule r u S) ∧ 2 * finrank (ZMod l) (LocalConditionsSubmodule r u S) = ∑ v ∈ S, finrank (ZMod l) (V v)) →
  (∀ S ⊇ S₁, ∀ S' ⊇ S, ∀ φ : LocalConditionsSubmodule r u S →ₗ[ZMod l] ZMod l, φ ≠ 0 →
    ∃ v ∉ S', ∃ t : ZMod l, t ≠ 0 ∧ ∀ g : LocalConditionsSubmodule r u S, r v g = (t * φ g) • u v) →
  ∀ c : P → ZMod l, (∀ S ⊇ S₁, ∀ a ∈ LocalConditionsSubmodule r u S, ∀ v ∉ S, r v a ≠ 0 → c v ≠ 0) →
  (∀ S ⊇ S₁, ∀ g ∈ LocalConditionsSubmodule r u S, ∀ g' ∈ LocalConditionsSubmodule r u S, ∑ v ∈ S, c v * B v (r v g) (r v g') = 0) →
  (∀ v, c v ≠ 0) ∧ ∀ S ⊇ S₁, ∀ α : ∀ v, V v,
    (∀ g ∈ LocalConditionsSubmodule r u S, ∑ v ∈ S, c v * B v (α v) (r v g) = 0) ↔ ∃ g ∈ LocalConditionsSubmodule r u S, ∀ v ∈ S, α v = r v g

def SumOfInvariantsVanishes (W : Subgroup (HE.GK ℚ)) (iv : LocalInvariantFamily l W) : Prop := ∀ S κ, IsOrbitRepresentativeCover l W ∅ S → IsTwistedTwoCocycle 1 κ → (∀ u, IsOffPlaceOrbits W S u → IsTwistedCoboundary 1 (rs W u κ)) →
  ∑ v ∈ S, iv v (rs W v κ) = 0

def FirstCyclotomicTrivialStatement : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ g : W, om l g.1 = 1) → (∀ κ : W → W → ZMod l, IsTwistedTwoCocycle 1 κ → (∀ u, IsTwistedCoboundary 1 (rs W u κ)) → IsTwistedCoboundary 1 κ) ∧
  ∃ iv : LocalInvariantFamily l W, (∀ u, DetectsTwoCoboundaries (iv u) ∧ LocalCupProductDuality l W u) ∧ SumOfInvariantsVanishes l W iv ∧
    (∀ iv' : LocalInvariantFamily l W, (∀ u, DetectsTwoCoboundaries (iv' u)) → SumOfInvariantsVanishes l W iv' → ∃ t : ZMod l, ∀ u κ, IsTwistedTwoCocycle 1 κ → iv' u κ = t * iv u κ) ∧
    ∀ S, IsOrbitRepresentativeCover l W ∅ S → Finite (CocyclesUnramifiedOutside l W S) ∧ ∀ α : (v : S) → (D W v.1 → ZMod l), (∀ v, α v ∈ ContinuousModPrimeCharacters l (D W v.1)) →
      (∃ χ ∈ ContinuousModPrimeCharacters l W, ∀ v : S, α v = rs1 W v.1 χ) ∧
      ((∀ χ ∈ CocyclesUnramifiedOutside l W S, ∑ v : S, iv v.1 (cup 1 (α v) (rs1 W v.1 χ)) = 0) ↔ ∃ χ ∈ CocyclesUnramifiedOutside l W S, ∀ v : S, α v = rs1 W v.1 χ)

def Bd : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ g : W, om l g.1 = 1) → ∀ S (κ : W → W → ZMod l), IsOrbitRepresentativeCover l W ∅ S → CocyclesUnramifiedOutside l W S ⊓ VanishingOnDecompositionGroups l W S = ⊥ → IsTwistedTwoCocycle 1 κ → TwoCochainFactorsThroughQuotient l W S κ →
  (∀ v ∈ S, IsTwistedCoboundary 1 (rs W v κ)) → ∃ f, FactorsThroughMaximalQuotient l W S f ∧ κ = dd 1 f

def CharacterExtensionFromKernel : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (c : W), Q2 l W c → ∀ b,
  (∀ χ ∈ ContinuousModPrimeCharacters l (CyclotomicCharacterKernel₂ l W), (∀ g g' : CyclotomicCharacterKernel₂ l W, g'.1 = c * g.1 * c → χ g' = ty l W b c * χ g) ↔
    ∃ f ∈ Z1 (ty l W b), f c = 0 ∧ ∀ g : CyclotomicCharacterKernel₂ l W, f g = χ g) ∧
  (∀ f ∈ Z1 (ty l W b), f c = 0 → (∀ g : CyclotomicCharacterKernel₂ l W, f g = 0) → f = 0) ∧
  ∀ κ, IsTwistedTwoCocycle (ty l W b) κ → IsTwistedCoboundary 1 (r2 (CyclotomicCharacterKernel₂ l W) fun g h => κ (c * g * c) (c * h * c) - ty l W b c * κ g h)

def ThirdCyclotomicTrivialStatement : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ g : W, om l g.1 = 1) → ∀ c : HE.GK ℚ, TwoAdicTraceWeights.IsComplexConjugation₇ c → (∀ g ∈ W, c * g * c ∈ W) → ∀ iv : LocalInvariantFamily l W, (∀ u, DetectsTwoCoboundaries (iv u)) → SumOfInvariantsVanishes l W iv →
  ∀ (u u' : Pf) (κ : D W u → D W u → ZMod l) (κ' : D W u' → D W u' → ZMod l), u'.1 = HE.act c u.1 → IsTwistedTwoCocycle 1 κ →
    (∀ (g h : D W u) (g' h' : D W u'), g'.1.1 = c * g.1.1 * c → h'.1.1 = c * h.1.1 * c → κ' g' h' = κ g h) →
    iv u' κ' = - iv u κ

def BilinearPairingLemma : Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup V'] [Module k V']
  (b : V →ₗ[k] V' →ₗ[k] k) (Λ L : Submodule k V) (Λ' L' : Submodule k V'), Function.Bijective b.flip →
  (∀ y, y ∈ Λ' ↔ ∀ x ∈ Λ, b x y = 0) → (∀ y, y ∈ L' ↔ ∀ x ∈ L, b x y = 0) →
  finrank k (Λ ⊓ L : Submodule k V) + finrank k V = finrank k (Λ' ⊓ L' : Submodule k V') + finrank k Λ + finrank k L

end PrimeExponentGaloisCohomology
end G
end PadicSections
