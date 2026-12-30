import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.SplitPlaces
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.FreeGroupRelations

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module

def lc {l : ℕ} {J A : Type} [Fintype J] [AddCommGroup A] [Module (ZMod l) A] (y : J → ZMod l) (α : J → A) : A := ∑ j, y j • α j

variable (l : ℕ) [Fact l.Prime]

def PlacesOverPrime₄ (S : Finset Pf) : Finset Pf := S.filter fun v => ¬ IsPlaceAwayFromPrime l v.1
def PlacesAwayFromPrime (S : Finset Pf) : Finset Pf := S.filter fun v => IsPlaceAwayFromPrime l v.1
def H0 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (b : Bool) : Submodule (ZMod l) (W → ZMod l) := H1 l W c S b ⊓ VanishingOnDecompositionGroups l W (PlacesOverPrime₄ l S)
def ClassesTrivialAwayFromPrime (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (b : Bool) : Submodule (ZMod l) (W → ZMod l) := H1 l W c S b ⊓ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S)
def ClassesTrivialOffOnePlace (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (w : Pf) : Submodule (ZMod l) (W → ZMod l) := H1 l W c S true ⊓ VanishingOnDecompositionGroups l W (S.erase w)
def EverywhereUnramifiedCocycles (W : Subgroup (HE.GK ℚ)) (c : W) (b : Bool) : Submodule (ZMod l) (W → ZMod l) :=
  Submodule.span (ZMod l) {f | f ∈ Z1 (ty l W b) ∧ f c = 0 ∧ ∀ u, ∀ g ∈ InertiaInDecomposition W u, f g = 0}
def rho (W : Subgroup (HE.GK ℚ)) (c : W) : ℕ := finrank (ZMod l) (EverywhereUnramifiedCocycles l W c true) + finrank (ZMod l) (EverywhereUnramifiedCocycles l W c false)
def ForallBoundedInvariantData (B₀ : ℕ) (X : ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], W → Finset Pf → LocalInvariantFamily l W → Prop) : Prop :=
  l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S : Finset Pf) (iv : LocalInvariantFamily l W), Q2 l W c → IsSplitPlaceRepresentativeSet l W S → IsLocalInvariantSystem l W c iv →
    rho l W c + 2 * #S + 1 ≤ B₀ → X W c S iv
def IsKernelSubgroupWithConjugation {W : Subgroup (HE.GK ℚ)} (c : W) (ψ : W → ZMod l) {W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (c' : W') : Prop :=
  c'.1 = c.1 ∧ ∀ g : W, g.1 ∈ W' ↔ ψ g = 0
def rW {A : Type} {W W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (f : W → A) : W' → A := fun g => f (Subgroup.inclusion h g)

def IsCyclicStepWithPrimes (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S : Finset Pf) (iv : LocalInvariantFamily l W) (S' : Finset Pf) (U : Subgroup W) {t : ℕ} (φ : Fin t → W)
    (ψ : W → ZMod l) : Prop :=
  ∃ Λ : Fin t ↪ Pf, Disjoint S' (univ.map Λ) ∧ IsSplitPlaceRepresentativeSet l W (S' ∪ univ.map Λ) ∧ ψ ∈ H1 l W c (S ∪ univ.map Λ) false ∧
    (∀ v ∈ S, IsUnramifiedFrobeniusCharacter l W v (rs1 W v ψ)) ∧ ψ ∈ VanishingOnDecompositionGroups l W (S' \ S) ∧ ∀ j, (∃ i ∈ InertiaInDecomposition W (Λ j), ψ i ≠ 0) ∧
      (∀ g : D W (Λ j), ∃ n : ℕ, (g : W)⁻¹ * φ j ^ n ∈ U) ∧ ∃ g : D W (Λ j), (g : W)⁻¹ * φ j ∈ U ∧
        ∀ χ ∈ ContinuousModPrimeCharacters l (D W (Λ j)), (∀ i ∈ InertiaInDecomposition W (Λ j), χ i = 0) → iv (Λ j) (cup 1 χ (rs1 W (Λ j) ψ)) = χ g

def CyclotomicKernelFamilyExists : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S', S ⊆ S' → IsSplitPlaceRepresentativeSet l W S' → ∃ t ≤ B₀, ∃ φ : Fin (t + 1) → W, (∀ j, φ j ∈ CyclotomicCharacterKernel₂ l W) ∧
  ∀ U : Subgroup W, U.Normal → IsOpen (U : Set W) → MaximalPrimePowerQuotientKernel l W S' ≤ U → ∀ δ ∈ ⁅CyclotomicCharacterKernel₂ l W, CyclotomicCharacterKernel₂ l W⁆,
    ∃ ψ, IsCyclicStepWithPrimes l W c S iv S' U (Function.update φ 0 (φ 0 * δ)) ψ ∧
      ∀ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'), IsKernelSubgroupWithConjugation l c ψ h c' → rho l W' c' ≤ rho l W c

def LocalFamiliesAndFunctional (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (w : Pf) (C : ℕ) {J : Type} [Fintype J] (X Y : Submodule (ZMod l) (J → ZMod l)) (α β : J → W → ZMod l)
    (j : (D W w → D W w → ZMod l) →ₗ[ZMod l] ZMod l) : Prop :=
  Fintype.card J ≤ finrank (ZMod l) X + C ∧ Fintype.card J ≤ finrank (ZMod l) Y + C ∧ DetectsTwoCoboundaries j ∧
    (∀ y ∈ Y, lc y α ∈ ClassesTrivialOffOnePlace l W c S w ∧ (lc y α = 0 → y = 0)) ∧ ∀ x ∈ X, lc x β ∈ ClassesTrivialOffOnePlace l W c S w
def Tq {I J : Type} [Fintype I] [Fintype J] (C : ℕ) (Y : Submodule (ZMod l) (J → ZMod l)) (Q : Submodule (ZMod l) (I × J → ZMod l)) : Prop :=
  Fintype.card I * finrank (ZMod l) Y ≤ finrank (ZMod l) Q + C ∧ ∀ T ∈ Q, ∀ i, (fun k => T (i, k)) ∈ Y

def T3 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (w : Pf) (C : ℕ) {I J : Type} [Fintype I] [Fintype J] (z : I → W → ZMod l) (E : J → I → J → ZMod l) : Prop :=
  ∃ (X Y : Submodule (ZMod l) (J → ZMod l)) (Q : Submodule (ZMod l) (I × J → ZMod l)) (α β : J → W → ZMod l) (θ : I × J → W → ZMod l)
    (j : (D W w → D W w → ZMod l) →ₗ[ZMod l] ZMod l), LocalFamiliesAndFunctional l W c S w C X Y α β j ∧ Tq l C Y Q ∧
    (∀ y ∈ Y, ∀ x ∈ X, IsTwistedCoboundary 1 (rs W w (cup (ty l W true) (lc y α) (lc x β)))) ∧
    ∀ T ∈ Q, FactorsThroughMaximalQuotient l W S (lc T θ) ∧ dd 1 (lc T θ) = lc T (fun p => cup (ty l W true) (z p.1) (α p.2)) ∧
      ∀ x ∈ X, j (rs W w (cup (ty l W true) (lc T θ) (lc x β))) = ∑ k, ∑ p, x k * T p * E k p.1 p.2

def T4 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (w : Pf) (C : ℕ) {I J : Type} [Fintype I] [Fintype J] (z : I → W → ZMod l) (E : J → I → J → J → ZMod l) : Prop :=
  ∃ (X Y : Submodule (ZMod l) (J → ZMod l)) (Q : Submodule (ZMod l) (J × J → ZMod l)) (α β β₂ : J → W → ZMod l) (η : I → J → W → ZMod l)
    (a : J × J → W → ZMod l) (θ : I → J × J → W → ZMod l) (j : (D W w → D W w → ZMod l) →ₗ[ZMod l] ZMod l),
    LocalFamiliesAndFunctional l W c S w C X Y α β j ∧ Tq l C Y Q ∧ (∀ k, β₂ k ∈ ClassesTrivialOffOnePlace l W c S w ∧ ∀ i, FactorsThroughMaximalQuotient l W S (η i k) ∧
      η i k ∈ VanishingOnDecompositionGroups l W (PlacesOverPrime₄ l S) ∧ dd (ty l W true) (η i k) = cup (ty l W true) (z i) (β₂ k)) ∧
    ∀ T ∈ Q, FactorsThroughMaximalQuotient l W S (lc T a) ∧ dd 1 (lc T a) = lc T (fun p => cup (ty l W true) (β₂ p.1) (α p.2)) ∧ ∀ i,
      FactorsThroughMaximalQuotient l W S (lc T (θ i)) ∧ dd 1 (lc T (θ i)) = cup 1 (z i) (lc T a) + lc T (fun p => cup (ty l W true) (η i p.1) (α p.2)) ∧
      ∀ x ∈ X, j (rs W w (cup (ty l W true) (lc T (θ i)) (lc x β))) = ∑ k, ∑ p, x k * T p * E k i p.1 p.2

def IsCorestrictionOnKernel {H : Type} [Group H] [TopologicalSpace H] (a b' b : H → ZMod l) : Prop :=
  IsLocallyConstant b' ∧ (∀ g h, a g = 0 → a h = 0 → b' (g * h) = b' g + b' h) ∧ ∀ ι, a ι = 1 → b ι = b' (ι ^ l)

def FreeLocalDataAt (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (w : Pf) {J K : Type} (β₀ β₁ : J → W → ZMod l) (η : K → W → ZMod l) : Prop :=
  ∃ (ξ : D W w → ZMod l) (α' β' : J → D W w → ZMod l), IsUnramifiedFrobeniusCharacter l W w ξ ∧ (∀ k, IsTwistedCoboundary 1 (cup 1 (rs1 W w (η k)) ξ)) ∧
    (∀ k, IsLocallyConstant (α' k) ∧ dd 1 (α' k) = cup 1 (rs1 W w (β₁ k)) ξ ∧ IsCorestrictionOnKernel l ξ (β' k) (rs1 W w (β₀ k))) ∧
    ∀ k k', ∃ f : D W w → ZMod l, IsLocallyConstant f ∧ ∀ g h, ξ g = 0 → ξ h = 0 → dd 1 f g h = α' k g * β' k' h

def Y3 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S S' : Finset Pf) (w : Pf) {I J : Type} (z : I → W → ZMod l) (β₀ β₁ : J → W → ZMod l)
    (η₀ : J → I → W → ZMod l) (η₁ : I → J → W → ZMod l) (ω : J → I → J → W → ZMod l) : Prop :=
  (∀ i, z i ∈ H1 l W c S true ⊓ VanishingOnDecompositionGroups l W {w}) ∧ LinearIndependent (ZMod l) β₁ ∧ (∀ k, β₀ k ∈ ClassesTrivialOffOnePlace l W c S w ∧ β₁ k ∈ ClassesTrivialOffOnePlace l W c S w) ∧
    (∀ k i, FactorsThroughMaximalQuotient l W S (η₀ k i) ∧ η₀ k i ∈ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S) ∧ dd 1 (η₀ k i) = cup (ty l W true) (β₀ k) (z i) ∧
      FactorsThroughMaximalQuotient l W S (η₁ i k) ∧ dd 1 (η₁ i k) = cup (ty l W true) (z i) (β₁ k) ∧ ∀ k', FactorsThroughMaximalQuotient l W S' (ω k i k') ∧
        dd (ty l W true) (ω k i k') = cup 1 (β₀ k) (η₁ i k') + cup (ty l W true) (η₀ k i) (β₁ k')) ∧
    FreeLocalDataAt l W w β₀ β₁ fun p : I × J => η₁ p.1 p.2

def Y4 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S S' : Finset Pf) (w : Pf) {I J : Type} (z : I → W → ZMod l) (β₀ β₂ β₁ : J → W → ZMod l)
    (η₀ : J → I → W → ZMod l) (η₂ : I → J → W → ZMod l) (γ : J → J → W → ZMod l) (η₀₂ : J → I → J → W → ZMod l) (η₂₁ : I → J → J → W → ZMod l)
    (ω : J → I → J → J → W → ZMod l) : Prop :=
  (∀ i, z i ∈ H0 l W c S false) ∧ LinearIndependent (ZMod l) β₁ ∧
    (∀ k, β₀ k ∈ ClassesTrivialOffOnePlace l W c S w ∧ β₂ k ∈ ClassesTrivialOffOnePlace l W c S w ∧ β₁ k ∈ ClassesTrivialOffOnePlace l W c S w) ∧
    (∀ k i, FactorsThroughMaximalQuotient l W S (η₀ k i) ∧ η₀ k i ∈ VanishingOnDecompositionGroups l W S ∧ dd (ty l W true) (η₀ k i) = cup 1 (β₀ k) (z i) ∧
      FactorsThroughMaximalQuotient l W S (η₂ i k) ∧ η₂ i k ∈ VanishingOnDecompositionGroups l W (PlacesOverPrime₄ l S) ∧ dd (ty l W true) (η₂ i k) = cup (ty l W true) (z i) (β₂ k)) ∧
    (∀ k k', FactorsThroughMaximalQuotient l W S (γ k k') ∧ dd 1 (γ k k') = cup (ty l W true) (β₂ k) (β₁ k') ∧ ∀ i,
      FactorsThroughMaximalQuotient l W S (η₀₂ k i k') ∧ η₀₂ k i k' ∈ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S) ∧
      dd 1 (η₀₂ k i k') = cup (ty l W true) (β₀ k) (η₂ i k') + cup (ty l W true) (η₀ k i) (β₂ k') ∧
      FactorsThroughMaximalQuotient l W S (η₂₁ i k k') ∧ dd 1 (η₂₁ i k k') = cup 1 (z i) (γ k k') + cup (ty l W true) (η₂ i k) (β₁ k') ∧
      ∀ k₀, FactorsThroughMaximalQuotient l W S' (ω k₀ i k k') ∧ dd (ty l W true) (ω k₀ i k k') =
        cup 1 (β₀ k₀) (η₂₁ i k k') + cup 1 (η₀ k₀ i) (γ k k') + cup (ty l W true) (η₀₂ k₀ i k) (β₁ k')) ∧
    FreeLocalDataAt l W w β₀ β₁ fun p : I × J × J => η₂₁ p.1 p.2.1 p.2.2

def IsConstantOnCosets {H A : Type} [Group H] (U : Subgroup H) (f : H → A) : Prop := ∀ g, ∀ n ∈ U, f (g * n) = f g

def P3 : Prop := ∀ B₀, ∃ C, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S', S ⊆ S' → ∀ w ∈ PlacesOverPrime₄ l S, ∀ (I J : Type) [Fintype I] [Fintype J]
  (z : I → W → ZMod l) (β₀ β₁ : J → W → ZMod l) η₀ η₁ ω, Y3 l W c S S' w z β₀ β₁ η₀ η₁ ω → ∃ f : J → I → J → ZMod l,
    ∀ (U : Subgroup W) (t : ℕ) (φ : Fin t → W) (ψ : W → ZMod l) (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'),
      t ≤ B₀ + 1 → (∀ j, φ j ∈ CyclotomicCharacterKernel₂ l W) → IsCyclicStepWithPrimes l W c S iv S' U φ ψ → IsKernelSubgroupWithConjugation l c ψ h c' → rho l W' c' ≤ rho l W c →
      (∀ k, IsConstantOnCosets U (β₀ k) ∧ (∀ j, β₀ k (φ j) = 0) ∧ ∀ i, IsConstantOnCosets U (η₀ k i) ∧ (∀ j, η₀ k i (φ j) = 0) ∧ ∀ k', IsConstantOnCosets U (ω k i k')) →
      T3 l W' c' S w C (fun i => rW h (z i)) fun k i k' => f k i k' + ∑ j, ω k i k' (φ j)

def P4 : Prop := ∀ B₀, ∃ C, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S', S ⊆ S' → ∀ w ∈ PlacesOverPrime₄ l S, ∀ (I J : Type) [Fintype I] [Fintype J]
  (z : I → W → ZMod l) (β₀ β₂ β₁ : J → W → ZMod l) η₀ η₂ γ η₀₂ η₂₁ ω, Fintype.card I ≤ B₀ →
  Y4 l W c S S' w z β₀ β₂ β₁ η₀ η₂ γ η₀₂ η₂₁ ω → ∃ f : J → I → J → J → ZMod l,
    ∀ (U : Subgroup W) (t : ℕ) (φ : Fin t → W) (ψ : W → ZMod l) (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'),
      t ≤ B₀ + 1 → (∀ j, φ j ∈ CyclotomicCharacterKernel₂ l W) → IsCyclicStepWithPrimes l W c S iv S' U φ ψ → IsKernelSubgroupWithConjugation l c ψ h c' → rho l W' c' ≤ rho l W c →
      (∀ k, IsConstantOnCosets U (β₀ k) ∧ (∀ j, β₀ k (φ j) = 0) ∧ ∀ i, IsConstantOnCosets U (η₀ k i) ∧ (∀ j, η₀ k i (φ j) = 0) ∧ ∀ k',
        IsConstantOnCosets U (η₀₂ k i k') ∧ (∀ j, η₀₂ k i k' (φ j) = 0) ∧ ∀ k'', IsConstantOnCosets U (ω k i k' k'')) →
      T4 l W' c' S w C (fun i => rW h (z i)) fun k i k' k'' => f k i k' k'' + ∑ j, ω k i k' k'' (φ j)

def F3 : Prop := ∀ B₀ m, ∃ d₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S', S ⊆ S' → IsSplitPlaceRepresentativeSet l W S' → HasNoLocallyTrivialClasses l W c S' → ∀ w ∈ PlacesOverPrime₄ l S, d₀ ≤ dg W w →
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (z : I → W → ZMod l) (A : K → W → ZMod l) (t : ℕ) (φ : Fin t → W),
    Fintype.card I + Fintype.card J + Fintype.card K + t ≤ m → (∀ i, z i ∈ H1 l W c S true ⊓ VanishingOnDecompositionGroups l W {w}) →
    LinearIndependent (ZMod l) A → ∃ (β₀ β₁ : J → W → ZMod l), ∃ η₀ η₁ ω, Y3 l W c S S' w z β₀ β₁ η₀ η₁ ω ∧
      LinearIndependent (ZMod l) (Sum.elim A (Sum.elim β₀ β₁)) ∧ ∀ k j, β₀ k (φ j) = 0 ∧ ∀ i, η₀ k i (φ j) = 0

def F4 : Prop := ∀ B₀ m, ∃ d₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S', S ⊆ S' → IsSplitPlaceRepresentativeSet l W S' → HasNoLocallyTrivialClasses l W c S' → ∀ w ∈ PlacesOverPrime₄ l S, d₀ ≤ dg W w →
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (z : I → W → ZMod l) (A : K → W → ZMod l) (t : ℕ) (φ : Fin t → W),
    Fintype.card I + Fintype.card J + Fintype.card K + t ≤ m → (∀ i, z i ∈ H0 l W c S false) → LinearIndependent (ZMod l) A →
    ∃ (β₀ β₂ β₁ : J → W → ZMod l), ∃ η₀ η₂ γ η₀₂ η₂₁ ω, Y4 l W c S S' w z β₀ β₂ β₁ η₀ η₂ γ η₀₂ η₂₁ ω ∧
      LinearIndependent (ZMod l) (Sum.elim A (Sum.elim β₀ (Sum.elim β₂ β₁))) ∧
      ∀ k j, β₀ k (φ j) = 0 ∧ ∀ i, η₀ k i (φ j) = 0 ∧ ∀ k', η₀₂ k i k' (φ j) = 0

def IsUnipotentSystem {H : Type} [Group H] {n : ℕ} (m : Fin n → Fin n → H → ZMod l) : Prop :=
  ∀ i j g h, i < j → m i j (g * h) = m i j g + m i j h + ∑ k ∈ univ.filter (fun k => i < k ∧ k < j), m i k g * m k j h
def UnipotentSystemLowerCentral : Prop := ∀ (H : Type) [Group H],
  (∀ (n : ℕ) (m : Fin n → Fin n → H → ZMod l), IsUnipotentSystem l m → ∀ e : ℕ, ∀ δ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup H) e, ∀ i j : Fin n, i < j →
    (j : ℕ) ≤ i + e → m i j δ = 0) ∧
  ∀ (n : ℕ) (K A : Type) [Fintype K] [Fintype A] (χ : K → H → ZMod l) (s : A → Fin (n + 1) → K) (p : K → Fin (n + 1))
    (m : A → Fin (n + 2) → Fin (n + 2) → H → ZMod l) (f : A → ZMod l), LinearIndependent (ZMod l) χ →
    (∀ k g h, χ k (g * h) = χ k g + χ k h) → s.Injective → (∀ a i, p (s a i) = i) →
    (∀ a, IsUnipotentSystem l (m a) ∧ ∀ i : Fin (n + 1), m a i.castSucc i.succ = χ (s a i)) →
    ∃ δ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup H) n, ∀ a, m a 0 (Fin.last (n + 1)) δ = f a

end PrimeExponentGaloisCohomology
end G
end PadicSections
