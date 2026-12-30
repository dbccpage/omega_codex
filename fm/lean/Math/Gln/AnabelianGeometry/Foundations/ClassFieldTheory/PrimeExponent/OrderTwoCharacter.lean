import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.EvenCharacters
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.SumOfInvariants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.VariablePrime

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring EigensystemSetClause)
open scoped commutatorElement

variable (l : ℕ) [Fact l.Prime]

abbrev WittVectorsAlgClosure : Type := WittVector l (AlgebraicClosure (ZMod l))
def kE (E : IntermediateField ℚ_[l] (PadicAlgCl l)) : ℤ_[l] →+* E := (algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom

def WittVectorBaseProperties₂ : Prop := IsCompleteUnramifiedBase l (WittVectorsAlgClosure l) ∧ Nonempty (IsLocalRing.ResidueField (WittVectorsAlgClosure l) ≃+* AlgebraicClosure (ZMod l)) ∧
  ∃ z : ℤ_[l] →+* (WittVectorsAlgClosure l), ∀ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] E],
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra (WittVectorsAlgClosure l) O')
      (_ : Module.Finite (WittVectorsAlgClosure l) O') (_ : CharZero O') (ι : E →+* FractionRing O'),
      (∀ c : ℤ_[l], ι (algebraMap ℚ_[l] E (c : ℚ_[l])) =
        algebraMap O' (FractionRing O') (algebraMap (WittVectorsAlgClosure l) O' (z c))) ∧
      ∀ y : E, ‖(y : PadicAlgCl l)‖ ≤ 1 ↔ ι y ∈ Set.range (algebraMap O' (FractionRing O'))

def OrderTwoCharacterLevelStatement : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl l)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ) (M : Ideal (𝓞 (Fx W)) → ℕ)
  (Y : ℕ → Finset (Ideal (𝓞 (Fx W)) → Qb)) (C : ℝ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreMaximalAwayFromPrime l W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 * l ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  (∀ 𝔞, M 𝔞 ≠ 0) → (∀ d, 1 ≤ d → EigensystemSetClause W N M d (Y d)) →
  (∀ d : ℕ, 1 ≤ d → ((Y d).card : ℝ) ≤ C * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W))) →
  ∃ C' : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ X ⊆ Y d, ∃ 𝔫 : X → Ideal (𝓞 (Fx W)),
    (∀ x', IsCoprime (𝔫 x') (Ideal.span {(N : 𝓞 (Fx W))})) ∧
    ‖(l : PadicAlgCl l)‖ ^ (C' * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W) + 1) * Real.log d) ≤
      ‖j2 (Matrix.of fun (x'' x' : X) => x''.1 (𝔫 x')).det‖

def G1a : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (u : ValuationSubring (HE.Cl ℚ)) (J : Subgroup (HE.GK ℚ)) (A : Type)
  [Group A] [Finite A] (ψ : J →* A) (p f : ℕ) (φ : HE.GK ℚ) (i j : J), IsOpen (W : Set (HE.GK ℚ)) → IsPlaceAwayFromPrime l u →
  (∀ g, g ∈ J ↔ g ∈ W ∧ HE.InertAt g u) → IsPGroup l A → IsOpen (ψ.ker : Set J) → p.Prime → 1 ≤ f → φ ∈ W →
  HE.Fr p φ u f → j.1 = φ * i.1 * φ⁻¹ → ψ j = ψ i ^ p ^ f

def FreeProPrimeGroupFacts : Prop :=
  (∀ (ι : Type) [Fintype ι], ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (x : ι → Φ), IsPresented l Φ x ∅) ∧
  (∀ (ι : Type) [Fintype ι] (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : ι → Φ), IsPresented l Φ x ∅ →
    ∀ (H : Type) [Group H] [TopologicalSpace H], IsProP l H → ∀ y : ι → H, ∃ π : Φ →* H, Continuous π ∧ ⇑π ∘ x = y) ∧
  ∀ (W : Subgroup (HE.GK ℚ)) (S : Finset Pf), IsOpen (W : Set (HE.GK ℚ)) → IsSplitPlaceRepresentativeSet l W S →
    IsProP l ((CyclotomicCharacterKernel₂ l W).map (QuotientGroup.mk' (MaximalPrimePowerQuotientKernel l W S)))

def PlacesOverPrimeDegreeSum : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∃ S, IsOrbitRepresentativeCover l W ∅ S) ∧
  ∀ S, IsOrbitRepresentativeCover l W ∅ S → ∑ w ∈ PlacesOverPrime₄ l S, dg W w = Module.finrank ℚ (Fx W)

def CyclotomicCharacterProperties : Prop := (∀ c, TwoAdicTraceWeights.IsComplexConjugation₇ c → cyc l c = -1) ∧ Continuous (cyc l) ∧ ∀ (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), IsPlaceAwayFromPrime l u →
  (HE.InertAt g u → cyc l g = 1) ∧ ∀ p f : ℕ, p.Prime → HE.Fr p g u f → cyc l g = ((p ^ f : ℕ) : ℤ_[l])

def HasEisensteinTraceCongruence {W : Subgroup (HE.GK ℚ)} {E : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : W →* GL (Fin 2) E) : Prop :=
  FiniteDimensional ℚ_[l] E ∧ Continuous r ∧ ∀ g : W, ‖(((r g).1.trace : E) : PadicAlgCl l) - (1 + PadicProModularity.cy l g.1)‖ < 1

def RankTwoRepresentationStatement : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (c : W) (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (r : W →* GL (Fin 2) E), Q2 l W c → HasEisensteinTraceCongruence l r → (r c).1.det = -1 →
  ∃ (E' : IntermediateField ℚ_[l] (PadicAlgCl l)) (hE : E ≤ E') (h : GL (Fin 2) E'), FiniteDimensional ℚ_[l] E' ∧
    h.1 * (r c).1.map (IntermediateField.inclusion hE) * (h⁻¹).1 = !![1, 0; 0, -1] ∧ ∀ g ∈ CyclotomicCharacterKernel₂ l W, ∀ i j,
      ‖(((h.1 * (r g).1.map (IntermediateField.inclusion hE) * (h⁻¹).1 - 1) i j : E') : PadicAlgCl l)‖ < 1

def RepresentationsArePointsOverWitt : Prop := l ≠ 2 → ∃ z : ℤ_[l] →+* WittVectorsAlgClosure l, ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))) (S : Finset Pf) (a d s y₀ y₁ : ℕ)
  (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d s → W) (u : Fin s → Pf)
  (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) (ρ : Φ →* GL (Fin 2) (R0 (WittVectorsAlgClosure l) (Fin a) (Fin d × Bool) s)), Q2 l W c → IsSplitPlaceRepresentativeSet l W S →
  (∀ v : Pf, IsOffPlaceOrbits W S v ↔ IsPlaceAwayFromPrime l v.1 ∧ pu W v.1 ∉ T) → IsGaloisQuotientPresentation l W c S x π g u → (∀ i, π (r₀ i) = 1) → (∀ j, π (r₁ j) = 1) →
  IsUniversalFreeGroupRep x (fun i => z (cyc l (g (Sum.inl i)).1)) ρ →
  ∀ (P : ℕ) (E : Fin P → IntermediateField ℚ_[l] (PadicAlgCl l)) (r : ∀ p, W →* GL (Fin 2) (E p)), (∀ p, HasEisensteinTraceCongruence l (r p) ∧ Lc l W (kE l (E p)) T (r p)) →
    ∃ (E' : IntermediateField ℚ_[l] (PadicAlgCl l)) (hE : ∀ p, E p ≤ E') (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : Algebra (WittVectorsAlgClosure l) O') (_ : Module.Finite (WittVectorsAlgClosure l) O') (_ : CharZero O') (ι : E' →+* FractionRing O')
      (ξ : Fin P → (R0 (WittVectorsAlgClosure l) (Fin a) (Fin d × Bool) s →ₐ[WittVectorsAlgClosure l] O')),
      (∀ y : E', ‖(y : PadicAlgCl l)‖ ≤ 1 ↔ ι y ∈ Set.range (algebraMap O' (FractionRing O'))) ∧ ∀ p,
        IsAdmissibleRelationPoint (fun v => Ideal.absNorm (pu W (u v).1)) ρ r₀ r₁ (ξ p) ∧
        ((∀ f, ξ p ((ρ f).1 0 1) = 0) → ∀ w w' : W, (r p ⁅w, w'⁆).1.trace = 2) ∧
        ∀ (f : Φ) (w : W), π f = (w : W ⧸ MaximalPrimePowerQuotientKernel l W S) →
          algebraMap O' (FractionRing O') (ξ p ((ρ f).1 0 0 + (ρ f).1 1 1)) = ι (IntermediateField.inclusion (hE p) (r p w).1.trace) ∧
          algebraMap O' (FractionRing O') (ξ p ((ρ f).1 0 0 - (ρ f).1 1 1)) = ι (IntermediateField.inclusion (hE p) (r p (w * c)).1.trace)

def OddPrimeRepresentationStatement : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))) (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (r : W →* GL (Fin 2) E) (N : ℕ)
  (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l), Q2 l W c → AreMaximalAwayFromPrime l W T → Even (Module.finrank ℚ (Fx W)) → Even #T → HasEisensteinTraceCongruence l r →
  Lc l W (kE l E) T r → HasMarkedPresentationData l W c T → 4 * l ∣ N → N ≠ 0 → (∀ 𝔮 ∈ T, (N : 𝓞 (Fx W)) ∈ 𝔮) → PadicProModularity.IsNormMultiplicativeIdealSystem W N x →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u → x (pu W u) = (((r g).1.trace : E) : PadicAlgCl l)) →
  PadicProModularity.IsProModularSystem l W N x

def ExistsOrderTwoSplitSubgroup : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)), TwoAdicTraceWeights.IsOpenContainingConjugations W → S.Finite →
  ∃ (W' : Subgroup (HE.GK ℚ)) (c : W'), W' ≤ W ∧ RealCyclicPrimeChain W W' ∧ Q2 l W' c ∧ ∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ ¬ UnramifiedTowerFamily.Off S u.1 → CyclotomicTrivialOnDecomposition l W' u

def OpenSubgroupStepOddPrime : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (c : W) (S : Set (ValuationSubring ℚ)) (U : Subgroup W) (m : ℕ), Q2 l W c → S.Finite →
  (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ ¬ UnramifiedTowerFamily.Off S u.1 → CyclotomicTrivialOnDecomposition l W u) → U.Normal → IsOpen (U : Set W) → U.relIndex (CyclotomicCharacterKernel₂ l W) = l ^ m →
  ∃ W' : Subgroup (HE.GK ℚ), W' ≤ W ∧ RealCyclicPrimeChain W W' ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), g.1 ∈ W' → u ≠ ⊤ → ¬ UnramifiedTowerFamily.Off S u → HE.act g.1 u = u → g ∈ U

def IsUnramifiedOrSpecialAtPlace (W : Subgroup (HE.GK ℚ)) {R : Type} [CommRing R] (κ : ℤ_[l] →+* R) (r : W →* GL (Fin 2) R) (u : ValuationSubring (HE.Cl ℚ)) : Prop :=
  (∀ i : W, HE.InertAt i.1 u → r i = 1) ∨ ∃ h : GL (Fin 2) R, ∀ g : W, HE.act g.1 u = u → ∃ b : R,
    (r g : Matrix (Fin 2) (Fin 2) R) = (h : Matrix (Fin 2) (Fin 2) R) * !![1, 0; b, κ (cyc l g.1)] *
      ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

def LocalShapeOddPrime : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (r : W →* GL (Fin 2) E) (u : ValuationSubring (HE.Cl ℚ)),
  FiniteDimensional ℚ_[l] E → TwoAdicTraceWeights.IsOpenContainingConjugations W → IsPlaceAwayFromPrime l u → Continuous r → (∀ g : W, (r g).1.det = kE l E (cyc l g.1)) →
  (∀ g : W, HE.act g.1 u = u → ∀ i j, ‖((((r g).1 - 1) i j : E) : PadicAlgCl l)‖ ≤ ‖(l : PadicAlgCl l)‖) →
  IsUnramifiedOrSpecialAtPlace l W (kE l E) r u

def LocalConditionsFromShape : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (R : Type) [CommRing R] (κ : ℤ_[l] →+* R)
  (r : W →* GL (Fin 2) R), TwoAdicTraceWeights.IsOpenContainingConjugations W → S.Finite → (∀ g : W, (r g).1.det = κ (cyc l g.1)) →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsPlaceAwayFromPrime l u → HE.InertAt g.1 u → UnramifiedTowerFamily.Off S u → r g = 1) → (∀ u, IsPlaceAwayFromPrime l u → IsUnramifiedOrSpecialAtPlace l W κ r u) →
  ∃ (W₂ : Subgroup (HE.GK ℚ)) (h : W₂ ≤ W) (_ : NumberField (Fx W₂)) (St : Finset (Ideal (𝓞 (Fx W₂)))),
    RealCyclicPrimeChain W W₂ ∧ AreMaximalAwayFromPrime l W₂ St ∧ (∀ u, u ≠ ⊤ → pu W₂ u ∈ St → ¬ UnramifiedTowerFamily.Off S u) ∧ Even (Module.finrank ℚ (Fx W₂)) ∧ Even #St ∧ Lc l W₂ κ St (r.comp (Subgroup.inclusion h))

def S0 : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)), PadicProModularity.IsEisensteinTraceRep l W S r →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W')) (c : W') (T : Finset (Ideal (𝓞 (Fx W')))) (E : IntermediateField ℚ_[l] (PadicAlgCl l))
    (r' : W' →* GL (Fin 2) E), RealCyclicPrimeChain W W' ∧ Q2 l W' c ∧ AreMaximalAwayFromPrime l W' T ∧ Even (Module.finrank ℚ (Fx W')) ∧ Even #T ∧
    (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ pu W' u.1 ∈ T → CyclotomicTrivialOnDecomposition l W' u) ∧ HasEisensteinTraceCongruence l r' ∧ Lc l W' (kE l E) T r' ∧ ∀ g : W',
      ∃ s, PadicProModularity.IsSqrtNearOne l s ((r (Subgroup.inclusion h g)).1.det / PadicProModularity.cy l g.1) ∧
        (((r' g).1.trace : E) : PadicAlgCl l) * s = (r (Subgroup.inclusion h g)).1.trace

def KummerImplicationFirst : Prop := ProfiniteCohomologyLemma l → KummerCocycleDescription l → G2 l
def KummerImplicationSecond : Prop := KummerCocycleDescription l → G3 l
def LoOf : Prop := ProfiniteCohomologyLemma l → ProfiniteCochainProperty l → ProfiniteCochainPropertyOddPrime l → G2 l → G3 l → Lo l
def ProfiniteCochainImplication : Prop := ProfiniteCochainProperty l → U0 l
def DecompositionFixedImplication : Prop := DecompositionFixedElements l → PlaceOverPrimeStatement l
def LocalCocycleDimensionOfKummer : Prop := KummerCocycleDescription l → DecompositionFixedElements l → PlaceOverPrimeStatement l → LocalCocycleDimension l
def KummerLocalDimensionImplication : Prop := KummerCocycleDescription l → DecompositionFixedElements l → LocalCocycleDimension l → UnramifiedFrobeniusCharExists l → LocalIntegerPlaceStatement l
def UpOf : Prop := CharacterExtensionFromKernel l → PlacesOverPrimeDegreeSum l → Up l
def GcOf : Prop := KummerCocycleDescription l → LocalIntegerPlaceStatement l → LargePlaceSetCount l → GlobalCocycleFiniteSupport l
def RootsOfUnityCharacterReduction : Prop := ProfiniteCochainPropertyOddPrime l → GlobalCocycleFiniteSupport l → CharacterPropertyWithRootsOfUnity l
def OrderTwoCharacterReductionSecond : Prop := ProfiniteCohomologyLemma l → ProfiniteCochainProperty l → G3 l → Lo l → U0 l → LocalCocycleDimension l → UnramifiedFrobeniusCharExists l → GlobalCocycleFiniteSupport l → CharacterPropertyWithRootsOfUnity l → PlacesOverPrimeDegreeSum l → A1 l → A2 l → FirstCyclotomicTrivialStatement l
def BdOf : Prop := FirstCyclotomicTrivialStatement l → BilinearPairingLemma → TamePlaceCochainProperty l → CocycleRamificationCriterion l → Bd l
def OrderTwoCharacterReductionThird : Prop := FirstCyclotomicTrivialStatement l → ProfiniteCohomologyLemma l → LocalCocycleDimension l → UnramifiedFrobeniusCharExists l → CyclotomicCharacterProperties l → ThirdCyclotomicTrivialStatement l
def OrderTwoImplicationFirst : Prop := FirstCyclotomicTrivialStatement l → Bd l → CharacterExtensionFromKernel l → ThirdCyclotomicTrivialStatement l → ProfiniteCochainProperty l → LocalCocycleDimension l → UnramifiedFrobeniusCharExists l → GlobalCocycleFiniteSupport l → BilinearPairingLemma → CocycleRamificationCriterion l → N3 l
def OrderTwoImplicationSecond : Prop := BilinearPairingLemma → PlacesOverPrimeDegreeSum l → CocycleRamificationCriterion l → CharacterExtensionFromKernel l → ProfiniteCohomologyLemma l → K0 l
def OrderTwoImplicationThird : Prop := K0 l → TamePlaceCochainProperty l → CocycleRamificationCriterion l → H2 l
def OrderTwoImplicationFourth : Prop := ProfiniteCohomologyLemma l → CharacterExtensionFromKernel l → TamePlaceCochainProperty l → CocycleRamificationCriterion l → EvenCharacterStepStatement l
def OrderTwoImplicationFifth : Prop := ProfiniteCohomologyLemma l → CharacterExtensionFromKernel l → K0 l → BilinearPairingLemma → CocycleRamificationCriterion l → EvenCharacterStepStatement l → CyclotomicKernelFamilyExists l
def OrderTwoImplicationSixth : Prop := N3 l → FirstCyclotomicTrivialStatement l → ProfiniteCohomologyLemma l → G2 l → K0 l → H2 l → F3 l
def OrderTwoImplicationSeventh : Prop := N3 l → FirstCyclotomicTrivialStatement l → ProfiniteCohomologyLemma l → G2 l → K0 l → H2 l → F4 l
def OrderTwoImplicationEighth : Prop := N3 l → ProfiniteCohomologyLemma l → K0 l → H2 l → TamePlaceCochainProperty l → CocycleRamificationCriterion l → Up l → P3 l
def OrderTwoImplicationNinth : Prop := N3 l → ProfiniteCohomologyLemma l → K0 l → H2 l → TamePlaceCochainProperty l → CocycleRamificationCriterion l → Up l → P4 l
def RnOf : Prop := K0 l → CharacterExtensionFromKernel l → CyclotomicKernelFamilyExists l → Up l → F3 l → F4 l → P3 l → P4 l → UnipotentSystemLowerCentral l → ExistsSubgroupUniformBound l
def SubgroupWithBasesReduction : Prop := N3 l → K0 l → ExistsSubgroupUniformBound l → ExistsSubgroupWithBases l
def QuotientPresentationOfFreeGroup : Prop := FreeProPrimeGroupFacts l → CharacterExtensionFromKernel l → TamePlaceCochainProperty l → ExistsGaloisQuotientPresentation l
def MarkingImplicationOddPrime : Prop := MarkingAndUniversalRepOddPrime l → H2 l → ProfiniteCohomologyLemma l → CharacterExtensionFromKernel l → LF l
def LargeRankBoundReduction : Prop := K0 l → LF l → TensorSubspaceLemma → ThreeSubspaceDimensionLemma → PresentationLargeRankBound l
def PresentationRankImplication : Prop := N3 l → K0 l → ExistsSubgroupWithBases l → ExistsGaloisQuotientPresentation l → MarkingAndUniversalRepOddPrime l → PresentationLargeRankBound l → PlacesOverPrimeDegreeSum l → LA l
def CommutingMatricesImplication : Prop := CommutingMatricesModPrime l → PadicMatrixUnitLemma l → CyclotomicCharacterProperties l → N1l l → N1 l
def WittVectorBaseImplication : Prop := WittVectorBaseProperties₂ l → RankTwoRepresentationStatement l → CyclotomicCharacterProperties l → RepresentationsArePointsOverWitt l
def RelationsPointImplication : Prop := N1 l → MarkingAndUniversalRepOddPrime l → MarkedRelationsPointProperty l → PowerSeriesQuotientProperty l → OrderTwoCharacterLevelStatement l → WittVectorBaseProperties₂ l → PadicProModularity.Mx → CyclotomicCharacterProperties l → RepresentationsArePointsOverWitt l → OddPrimeRepresentationStatement l
def OpenSubgroupStepOddPrimeReduction : Prop := N3 l → OpenSubgroupStepOddPrime l
def LqOf : Prop := G1a l → UnramifiedFrobeniusCharExists l → CyclotomicCharacterProperties l → LocalShapeOddPrime l
def LocalShapeImplicationOddPrime : Prop := PadicProModularity.CompactGroupPadicRepLemma → CyclotomicCharacterProperties l → ExistsOrderTwoSplitSubgroup l → RankTwoRepresentationStatement l → OpenSubgroupStepOddPrime l → LocalShapeOddPrime l → LocalConditionsFromShape l → S0 l
def OrderTwoFinalImplication : Prop := l ≠ 2 → PadicProModularity.Mx → CyclotomicCharacterProperties l → S0 l → LA l → OddPrimeRepresentationStatement l → PI l

end PrimeExponentGaloisCohomology
end G
end PadicSections
