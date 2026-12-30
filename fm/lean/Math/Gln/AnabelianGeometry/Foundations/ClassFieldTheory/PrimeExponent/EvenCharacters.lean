import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.LinearCombinations

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module

variable (l : ℕ) [Fact l.Prime]

def IsCohomologyBasis (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (b : Bool) {m : ℕ} (z : Fin m → W → ZMod l) : Prop :=
  LinearIndependent (ZMod l) z ∧ Submodule.span (ZMod l) (Set.range z) = H0 l W c S b

def EvenCharacterFamiliesCondition (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) (w₁ : Pf) (C N : ℕ) {m₁ m₀ : ℕ} (z₁ : Fin m₁ → W → ZMod l) (z₀ : Fin m₀ → W → ZMod l) : Prop :=
  T3 l W c S w₁ C z₁ (fun (k : Fin N × Fin m₁) i k' => if k = k' ∧ k.2 = i then 1 else 0) ∧
    T4 l W c S w₁ C z₀ (fun (k : Fin N × Fin m₀) i k' k'' => if k = k' ∧ k = k'' ∧ k.2 = i then 1 else 0) ∧
    ∀ w ∈ (PlacesOverPrime₄ l S).erase w₁, ∃ z : Fin N → W → ZMod l, (∀ i, z i ∈ ClassesTrivialOffOnePlace l W c S w₁) ∧
      T3 l W c S w C z fun (k : Fin N) i k' => if k = i ∧ k = k' then 1 else 0

def IsRealInertDegreeStep (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) {W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (c' : W') : Prop :=
  c'.1 = c.1 ∧ RealCyclicPrimeChain W W' ∧ Q2 l W' c' ∧ IsSplitPlaceRepresentativeSet l W' S ∧ (∀ v ∈ S, dg W' v = l * dg W v ∧ ∀ v', SO W v v' → SO W' v v') ∧
    ∀ b, ∀ z ∈ H0 l W c S b, rW h z ∈ H0 l W' c' S b ∧ (rW h z = 0 → z = 0)

def Up : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S' U (t : ℕ) (φ : Fin t → W) ψ, IsCyclicStepWithPrimes l W c S iv S' U φ ψ →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'), IsKernelSubgroupWithConjugation l c ψ h c' ∧ IsRealInertDegreeStep l W c S h c'

def ExistsSubgroupUniformBound : Prop := ∀ B₀, ∃ C, ∀ N, ∃ d₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ w₁ ∈ PlacesOverPrime₄ l S,
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'), IsRealInertDegreeStep l W c S h c' ∧ rho l W' c' ≤ rho l W c ∧
    ((∀ w ∈ PlacesOverPrime₄ l S, d₀ ≤ dg W w) → ∃ (m₁ m₀ : ℕ) (z₁ : Fin m₁ → W → ZMod l) (z₀ : Fin m₀ → W → ZMod l),
      IsCohomologyBasis l W c S true z₁ ∧ IsCohomologyBasis l W c S false z₀ ∧ EvenCharacterFamiliesCondition l W' c' S w₁ C N (fun i => rW h (z₁ i)) fun i => rW h (z₀ i))

def ExistsSubgroupWithBases : Prop := ∀ B₀, ∃ C, ∀ N, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ w₁ ∈ PlacesOverPrime₄ l S,
  ∃ (W' : Subgroup (HE.GK ℚ)) (c' : W') (m₁ m₀ : ℕ) (z₁ : Fin m₁ → W' → ZMod l) (z₀ : Fin m₀ → W' → ZMod l),
    c'.1 = c.1 ∧ RealCyclicPrimeChain W W' ∧ Q2 l W' c' ∧ IsSplitPlaceRepresentativeSet l W' S ∧ (∀ v ∈ S, ∀ v', SO W v v' → SO W' v v') ∧
    rho l W' c' ≤ rho l W c ∧ (∀ w ∈ PlacesOverPrime₄ l S, N ≤ dg W' w) ∧ IsCohomologyBasis l W' c' S true z₁ ∧ IsCohomologyBasis l W' c' S false z₀ ∧
    EvenCharacterFamiliesCondition l W' c' S w₁ C N z₁ z₀

def IsGaloisQuotientPresentation (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S : Finset Pf) {a d s : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ)
    (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d s → W) (u : Fin s → Pf) : Prop :=
  IsPresented l Φ x ∅ ∧ Continuous π ∧ π.range = (CyclotomicCharacterKernel₂ l W).map (QuotientGroup.mk' _) ∧ (∀ y, π (x y) = (g y : W ⧸ MaximalPrimePowerQuotientKernel l W S)) ∧
    (∀ i, (g (Sum.inl i))⁻¹ * (c * g (Sum.inl i) * c) ∈ MaximalPrimePowerQuotientKernel l W S) ∧
    (∀ i, g (Sum.inr (Sum.inl i)) * (c * g (Sum.inr (Sum.inl i)) * c) ∈ MaximalPrimePowerQuotientKernel l W S) ∧
    u.Injective ∧ univ.image u = PlacesAwayFromPrime l S ∧ ∀ v,
      (∀ β, g (Sum.inr (Sum.inr (v, β, true))) = c * g (Sum.inr (Sum.inr (v, β, false))) * c) ∧
      ∃ p i : D W (u v), (p : W) = g (Sum.inr (Sum.inr (v, true, false))) ∧ (i : W) = g (Sum.inr (Sum.inr (v, false, false))) ∧
        IsFrobeniusAtValuationSubring W p.1.1 (u v).1 ∧ i ∈ InertiaInDecomposition W (u v) ∧ ∀ α ∈ ContinuousModPrimeCharacters l (D W (u v)), α p = 0 → α i = 0 → α = 0

def IsLetterAdaptedSpanningFamily (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) {a d s : ℕ} (g : PresentationLetter a d s → W) (b : Fin d → W → ZMod l) : Prop :=
  Submodule.span (ZMod l) (Set.range b) = ClassesTrivialAwayFromPrime l W c S true ∧ ∀ i j, b i (g (Sum.inr (Sum.inl j))) = if i = j then 1 else 0

def ExistsGaloisQuotientPresentation : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
  (x : PresentationLetter (finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S false)) (finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S true)) #(PlacesAwayFromPrime l S) → Φ) (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S), ∃ g u b,
    IsGaloisQuotientPresentation l W c S x π g u ∧ IsLetterAdaptedSpanningFamily l W c S g b

def LF : Prop := ∀ B₀, ∃ C, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ (a d s : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d s → W)
    (u : Fin s → Pf) (b : Fin d → W → ZMod l) e q t, IsGaloisQuotientPresentation l W c S x π g u → IsLetterAdaptedSpanningFamily l W c S g b → a ≤ B₀ → IsFreeGroupMarking l x e q t →
  (∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M] (ι : M →ₗ[ZMod l] (Fin d × Fin d → ZMod l)) (τ : M →ₗ[ZMod l] ZMod l),
    (∀ m f, FactorsThroughMaximalQuotient l W S f → f ∈ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S) → dd 1 f = lc (ι m) (fun p => cup (ty l W true) (b p.1) (b p.2)) → τ m = 0) →
    ∃ r, π r = 1 ∧ ∀ m, ∑ p, ι m p * q r p.1 p.2 = τ m) ∧
  ∃ (Q : Submodule (ZMod l) (Fin d × Fin d → ZMod l)) (Γ : Fin d × Fin d → W → ZMod l), d * d ≤ finrank (ZMod l) Q + C ∧
    (∀ T ∈ Q, FactorsThroughMaximalQuotient l W S (lc T Γ) ∧ lc T Γ ∈ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S) ∧ dd 1 (lc T Γ) = lc T fun p => cup (ty l W true) (b p.1) (b p.2)) ∧
    ∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M] (ι : M →ₗ[ZMod l] (Fin d × Fin d × Fin d → ZMod l)) (τ : M →ₗ[ZMod l] ZMod l),
      (∀ m i, (fun p => ι m (i, p)) ∈ Q ∧ (fun p : Fin d × Fin d => ι m (p.1, p.2, i)) ∈ Q) →
      (∀ m f, FactorsThroughMaximalQuotient l W S f → f ∈ VanishingOnDecompositionGroups l W (PlacesAwayFromPrime l S) →
        dd (ty l W true) f = lc (ι m) (fun p => cup 1 (b p.1) (Γ p.2) + cup (ty l W true) (Γ (p.1, p.2.1)) (b p.2.2)) → τ m = 0) →
      ∃ r, π r = 1 ∧ e r = 0 ∧ q r = 0 ∧ ∀ m, ∑ p, ι m p * t r p.1 p.2.1 p.2.2 = τ m

def TensorSubspaceLemma : Prop := ∀ (k A B E : Type) [Field k] [Fintype A] [Fintype B] [Fintype E] (C : ℕ) (Q : Submodule k (A × B → k))
  (Q' : Submodule k (B × E → k)) (ε : A × B × E → k), Fintype.card (A × B) ≤ finrank k Q + C →
  Fintype.card (B × E) ≤ finrank k Q' + C →
  (∀ T : A × B × E → k, (∀ i, (fun p => T (i, p)) ∈ Q') → (∀ i, (fun p : A × B => T (p.1, p.2, i)) ∈ Q) → ∑ p, T p * ε p = 0) →
  ∃ (X : Submodule k (A → k)) (Z : Submodule k (E → k)), Fintype.card A ≤ finrank k X + C ∧ Fintype.card E ≤ finrank k Z + C ∧
    ∀ x ∈ X, ∀ z ∈ Z, ∀ j, ∑ i, ∑ m, x i * z m * ε (i, j, m) = 0

def ThreeSubspaceDimensionLemma : Prop := ∀ (κ J : Type) [Field κ] [Fintype J] (d C ν : ℕ) (X Y Z : Submodule κ (J → κ)) (μ : J → κ)
  (a b c : (J → κ) →ₗ[κ] (Fin d → κ)), Fintype.card J ≤ finrank κ X + C → Fintype.card J ≤ finrank κ Y + C →
  Fintype.card J ≤ finrank κ Z + C → 2 * ν + 3 * C ≤ #{j | μ j ≠ 0} →
  (∀ ε : Fin d → Fin d → κ, (∀ x ∈ X, ∀ z ∈ Z, ∑ i, ∑ m, a x i * c z m * ε i m = ∑ j, μ j * x j * z j) →
    ν ≤ (Matrix.of ε).rank) ∧
  ∀ ε : Fin d → Fin d → Fin d → κ, (∀ y ∈ Y, b y = 0 → y = 0) →
    (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∑ i, ∑ n, ∑ m, a x i * b y n * c z m * ε i n m = ∑ j, μ j * x j * y j * z j) → LowRankConeCodimGe ν ε

def PresentationLargeRankBound : Prop := ∀ B₀ C ν, ∃ N, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ (a d s : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d s → W)
    (u : Fin s → Pf) (b : Fin d → W → ZMod l) e q t, IsGaloisQuotientPresentation l W c S x π g u → IsLetterAdaptedSpanningFamily l W c S g b → a ≤ B₀ → IsFreeGroupMarking l x e q t →
  ∀ w₁ ∈ PlacesOverPrime₄ l S, ∀ (m₁ m₀ : ℕ) (z₁ : Fin m₁ → W → ZMod l) (z₀ : Fin m₀ → W → ZMod l), (∀ w ∈ PlacesOverPrime₄ l S, N ≤ dg W w) →
    IsCohomologyBasis l W c S true z₁ → IsCohomologyBasis l W c S false z₀ → EvenCharacterFamiliesCondition l W c S w₁ C N z₁ z₀ →
    ∃ (r₀ : Fin (m₁ + #(PlacesOverPrime₄ l S)) → Φ) (r₁ : Fin (m₀ + (#(PlacesOverPrime₄ l S) - 1)) → Φ), (∀ i, π (r₀ i) = 1) ∧
      (∀ j, π (r₁ j) = 1 ∧ e (r₁ j) = 0 ∧ q (r₁ j) = 0) ∧ LR l ν (fun i => q (r₀ i)) fun j => t (r₁ j)

def A0 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) : Submodule (ZMod l) (W → ZMod l) := Submodule.span (ZMod l) {f | f ∈ H1 l W c (PlacesOverPrime₄ l S) false ∧ ∀ w ∈ PlacesOverPrime₄ l S, ∀ ξ ∈ ContinuousModPrimeCharacters l (D W w),
  (∀ g ∈ InertiaInDecomposition W w, ξ g = 0) → IsTwistedCoboundary 1 (cup 1 (rs1 W w f) ξ)}

def K0 : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => (PlacesOverPrime₄ l S).Nonempty ∧
  finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S true) + #(PlacesAwayFromPrime l S) + 1 = finrank ℚ (Fx W) + #(PlacesOverPrime₄ l S) + finrank (ZMod l) (H0 l W c S false) ∧
  finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S false) + #(PlacesAwayFromPrime l S) = 1 + #(PlacesOverPrime₄ l S) + finrank (ZMod l) (H0 l W c S true) ∧
  (∀ b, finrank (ZMod l) (H0 l W c S b) + #(PlacesOverPrime₄ l S) ≤ B₀) ∧ finrank (ZMod l) (H1 l W c S false) ≤ B₀ ∧
  finrank (ZMod l) (A0 l W c S) = 1 + finrank (ZMod l) (EverywhereUnramifiedCocycles l W c true) ∧
  (∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M] [Module.Finite (ZMod l) M] (α : ∀ v : Pf, M →ₗ[ZMod l] (D W v → ZMod l)),
    (∀ v ∈ S, ∀ m, α v m ∈ ContinuousModPrimeCharacters l (D W v)) → ∃ (M' : Submodule (ZMod l) M) (χ : M →ₗ[ZMod l] (W → ZMod l)), finrank (ZMod l) M ≤ finrank (ZMod l) M' + B₀ ∧
      ∀ m ∈ M', χ m ∈ H1 l W c S true ∧ ∀ v ∈ S, rs1 W v (χ m) = α v m) ∧
  ∃ S', S ⊆ S' ∧ IsSplitPlaceRepresentativeSet l W S' ∧ HasNoLocallyTrivialClasses l W c S' ∧ #S' ≤ #S + B₀

def H2 : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ (b : Bool) (M : Type) [AddCommGroup M] [Module (ZMod l) M] [Module.Finite (ZMod l) M]
  (κ : M →ₗ[ZMod l] (W → W → ZMod l)), (∀ m, IsTwistedTwoCocycle (ty l W b) (κ m) ∧ TwoCochainFactorsThroughQuotient l W S (κ m) ∧ κ m 1 1 = 0) →
  ∃ (M' : Submodule (ZMod l) M) (f : M →ₗ[ZMod l] (W → ZMod l)), finrank (ZMod l) M ≤ finrank (ZMod l) M' + 3 * B₀ ∧
    ∀ m ∈ M', FactorsThroughMaximalQuotient l W S (f m) ∧ dd (ty l W b) (f m) = κ m ∧ (b = true → f m c = 0)

def CocycleRamificationCriterion : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) (b : Bool) (f : W → ZMod l), IsOpen (W : Set (HE.GK ℚ)) → (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 → ¬ IsOffPlaceOrbits W S u) →
  IsLocallyConstant f → TwoCochainFactorsThroughQuotient l W S (dd (ty l W b) f) → f 1 = 0 → (∀ u, IsOffPlaceOrbits W S u → ∀ g ∈ InertiaInDecomposition W u, f g = 0) → FactorsThroughMaximalQuotient l W S f

def TamePlaceCochainProperty : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : Pf), IsOpen (W : Set (HE.GK ℚ)) → IsPlaceAwayFromPrime l u.1 → ∀ α β : D W u → ZMod l,
  IsLocallyConstant α → IsLocallyConstant β → (∀ g ∈ InertiaInDecomposition W u, ∀ h ∈ InertiaInDecomposition W u, α (g * h) = α g + α h ∧ β (g * h) = β g + β h) →
  (∀ g ∈ InertiaInDecomposition W u, β g = 0) ∨ ∃ t : ZMod l, ∀ g ∈ InertiaInDecomposition W u, α g = t * β g

def EvenCharacterStepStatement : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S' U (t : ℕ) (φ : Fin (t + 1) → W) ψ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'),
  S ⊆ S' → (∀ j, φ j ∈ CyclotomicCharacterKernel₂ l W) → (∀ b, ∀ f ∈ H1 l W c S b, IsConstantOnCosets U f) → IsCyclicStepWithPrimes l W c S iv S' U φ ψ → IsKernelSubgroupWithConjugation l c ψ h c' →
  Function.Bijective (fun (f : A0 l W c S) j => f.1 (φ j)) → Function.Bijective (fun (f : EverywhereUnramifiedCocycles l W c true) (j : Fin t) => f.1 (φ j.succ)) →
  rho l W' c' ≤ rho l W c

def HasMarkedPresentationData (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  ∃ (S : Finset Pf) (a d y₀ y₁ : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (x : PresentationLetter a d #T → Φ)
    (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d #T → W) (u : Fin #T → Pf) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ),
    IsSplitPlaceRepresentativeSet l W S ∧ (∀ v : Pf, IsOffPlaceOrbits W S v ↔ IsPlaceAwayFromPrime l v.1 ∧ pu W v.1 ∉ T) ∧ IsGaloisQuotientPresentation l W c S x π g u ∧ IsMarkedRelationSystem l x r₀ r₁ ∧
    (∀ i, π (r₀ i) = 1) ∧ (∀ j, π (r₁ j) = 1) ∧ a + #T ≤ 1 + y₀ ∧ d + #T ≤ finrank ℚ (Fx W) + y₁

def LA : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))), Q2 l W c → AreMaximalAwayFromPrime l W T →
  (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ pu W u.1 ∈ T → CyclotomicTrivialOnDecomposition l W u) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')) (c' : W') (T' : Finset (Ideal (𝓞 (Fx W')))),
    RealCyclicPrimeChain W W' ∧ Q2 l W' c' ∧ (∀ 𝔮', 𝔮' ∈ T' ↔ ∃ u, u ≠ ⊤ ∧ pu W u ∈ T ∧ pu W' u = 𝔮') ∧ #T' = #T ∧ HasMarkedPresentationData l W' c' T'

end PrimeExponentGaloisCohomology
end G
end PadicSections
