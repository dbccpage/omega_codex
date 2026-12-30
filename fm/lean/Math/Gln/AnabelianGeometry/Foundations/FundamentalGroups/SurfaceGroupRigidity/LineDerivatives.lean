import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.NonScalarCorner
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.LevelCoefficients
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.SeriesUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Slices
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.RootOfUnityValues
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix FrattiniFrame
def LineDerivativeStepFirst : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ f ∈ BoundedTorsionFunctionAlgebra l (T0 l g), f ≠ 0 ∧ ∀ t, f t ≠ 0 → Sim D H t
def LineDerivativeStepSecond : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup G) (r : H →* Matrix ι ι ℤ_[l]) (φ : Fin 2 → T0 l g →+ (ι → ℤ_[l]))
    (ψ : Fin 2 → Tor l (T0 l g)), (∀ i, IsStableCosetProjection D H r (φ i) (ψ i) ∧ Function.Injective (φ i)) → (∀ γ ∈ D.FoxRepresentationKernel, ∀ s, tau D γ (pb (φ 0) (ψ 0) s) = tau D γ (pb (φ 1) (ψ 1) s)) →
  (∀ s, pb (φ 0) (ψ 0) s = 1 ↔ pb (φ 1) (ψ 1) s = 1) ∧ ∀ a : ℤ_[l], (∀ y, φ 1 y = a • φ 0 y) → a ^ 2 = 1
def LineDerivativeStepThird : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∃ f ∈ BoundedTorsionFunctionAlgebra l (T0 l g), f ≠ 0 ∧ ∀ t, f t ≠ 0 → Imm D t
def EqualTracePairs : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∃ (Y : Finset (T0 l g × Kb l)) (Z : Finset (Matrix (J g) (J g) ℤ_[l])), (∀ p ∈ Y, p.1 ≠ 0) ∧ (∀ R ∈ Z, ∀ a : ℤ_[l], R ≠ a • 1) ∧
  ∀ t t' : Tor l (T0 l g), (∀ γ ∈ D.FoxRepresentationKernel, tau D γ t = tau D γ t') → t' = t ∨ t' = t⁻¹ ∨ (∃ p ∈ Y, t.1 p.1 = p.2 ∨ t'.1 p.1 = p.2) ∨ ∃ R ∈ Z, t' = Kal.tw R t
def GenericPadicVectorAvoidance : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (Y : Finset (ι → ℤ_[l])) (Z : Finset (Matrix ι ι ℤ_[l])), 0 ∉ Y → (∀ R ∈ Z, ∀ a : ℤ_[l], R ≠ a • 1) →
  ∃ e : (ι → ℤ_[l]) →+ ℤ_[l], e (Pi.single i₀ 1) = 1 ∧ (∀ y ∈ Y, e y ≠ 0) ∧ ∀ R ∈ Z, ∃ y : ι → ℤ_[l], e y = 0 ∧ e (R *ᵥ y) ≠ 0
def AuxiliaryKernelStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∃ (e : T0 l g →+ ℤ_[l]) (y : T0 l g) (s : Tor l ℤ_[l]), e y = 1 ∧ IsGenericTorsionCharacter D (pb e 1 s)
def GenericityIndependentOfGenerators : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ (x' : J g → F) (ab' : F → T0 l g) (G'' : Type) [Group G''] [TopologicalSpace G''] (D' : FoxMatrixLiftData l g G'' G), IsSurfacePresentation₂ l x' ab' → IsCompatibleFoxLift D' α x' ab' →
  ∀ t t' : Tor l (T0 l g), (∀ f, t'.1 (ab' f) = t.1 (ab f)) → IsGenericTorsionCharacter D t → IsGenericTorsionCharacter D' t'
def PadicMatrixGroupPureProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* Matrix ι ι ℤ_[l]), Continuous ρ → ∀ Fr : G → ℕ → Prop, CharactersDeterminedByWeight l Fr → (∀ (γ : G) (p : ℕ), Fr γ p → RootsHaveWeilWeight ((ρ γ).map (algebraMap ℤ_[l] (Kb l))).charpoly p 1) →
  ∃ (γ : G) (j : ℕ) (N : Matrix ι ι ℤ_[l]), IsCongruentOneModPow₂ 2 (ρ γ) ∧ IsNilpotent N ∧ IsMatrixLogarithm₂ (ρ γ) ((l : ℤ_[l]) ^ j • 1 + N) ∧ ∀ S : Submodule (Kb l) (ι → Kb l),
    (∀ δ, ∀ y ∈ S, (ρ δ).map (algebraMap ℤ_[l] (Kb l)) *ᵥ y ∈ S) → (∀ S' ≤ S, (∀ δ, ∀ y ∈ S', (ρ δ).map (algebraMap ℤ_[l] (Kb l)) *ᵥ y ∈ S') → S' = ⊥ ∨ S' = S) →
    ∃ c : Kb l, ∀ y ∈ S, (ρ γ).map (algebraMap ℤ_[l] (Kb l)) *ᵥ y = c • y
def LineDerivatives : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → ∀ c : ℝ, ∀ e : (ι → ℤ_[l]) →+ ℤ_[l],
  (∀ f : Tor l (ι → ℤ_[l]) → Kb l, Bd L c f → Bd L c (fun t => PowerSeries.coeff 1 (cf f t e)) ∧ ((∀ t, PowerSeries.coeff 1 (cf f t e) = 0) → ∀ (t : Tor l (ι → ℤ_[l])) (s : Tor l ℤ_[l]), f (pb e t s) = f t)) ∧
    ∀ t, ContinuousOn (fun f : Tor l (ι → ℤ_[l]) → Kb l => PowerSeries.coeff 1 (cf f t e)) {f | Bd L c f}
def TrOf : Prop := TwistedCocycleSpaceProperty → FibreClassCocycleProperty → ChartMatrixIdentities → FirstStepStatement → GenericityIndependentOfGenerators
def LineDerivativesOf : Prop := AuxiliaryStatementNineteen → UniqueBoundedSeries → LineDerivatives
def NonScalarCornerFirstOf : Prop := FrobeniusActionClosureProperties → FrobeniusActionWeights → SecondAuxiliaryStatement₂ → OtherWeightCocyclePrincipal → NonScalarCornerFirst
def NonScalarCornerImplication : Prop := LineDerivatives → FactorFibresProperty → OuterActionFactorSecond → ChartMatrixIdentities → FirstAuxiliaryTheorem → ReductionUnderProductsAndSeries → SymplecticCommutantProperty → AugmentationIdealRepresentationProperty → RootOfUnityValueProperty → NonScalarCornerThird
def NonScalarCornerFourthReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusFrameProperty → CocycleModelProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → NonScalarCornerSecond → NonScalarCornerThird → NonScalarCornerFourth
def NeOf : Prop := FrobeniusActionClosureProperties → FrobeniusActionWeights → ProEllAutomorphismProperty → RankOneCentraliserCharpoly → ThreePrimesMatrixProperty → NonScalarCornerFifth
def LineDerivativeFirstReduction : Prop := FactorFibresProperty → OuterActionFactorSecond → ChartMatrixIdentities → FirstAuxiliaryTheorem → ReductionUnderProductsAndSeries → SymplecticCommutantProperty → AdGeneratesEndSl → LineDerivativeStepFirst
def LineDerivativeSecondReduction : Prop := FactorFibresProperty → OuterActionFactorSecond → ChartMatrixIdentities → FirstAuxiliaryTheorem → ReductionUnderProductsAndSeries → SymplecticCommutantProperty → MapOfEqualTraces → LineDerivativeStepFirst → LineDerivativeStepSecond
def LineDerivativeStepThirdOf : Prop := LineDerivatives → PrimitiveMinorsCocycle → EigenvalueOnForms → CosetWithFinitelyManyImages → LineDerivativeStepSecond → LineDerivativeStepThird
def KfOf : Prop := LatticeBoundedFunctionFourthProperty → CosetWithFinitelyManyImages → LineDerivativeStepSecond → EqualTracePairs
def EqualTracePairsImplication : Prop := LatticeBoundedFunctionThirdProperty → TorsionCharFiberFinite → GenericPadicVectorAvoidance → LineDerivativeStepFirst → LineDerivativeStepThird → EqualTracePairs → AuxiliaryKernelStatement
end OuterAction₂
end G
end PadicSections

