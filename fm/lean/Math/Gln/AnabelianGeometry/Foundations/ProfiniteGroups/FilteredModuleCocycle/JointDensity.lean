import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredModuleCocycle.FaithfulCocycle
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.GenusAndCusps
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.Saturation

namespace PadicSections.G.OuterAction₂
open Kal Matrix FrattiniFrame

def JointlyDense {l g : ℕ} [Fact l.Prime] {i₀ : Fin g} {Γ : Type} [Group Γ] (z : Kb l) (P₀ : Γ →* Matrix (I0 i₀) (I0 i₀) (Kb l)) : Prop := ∀ (ε : ℚ_[l]) (Bm : Matrix (I0 i₀) (I0 i₀) (Kb l)),
  (∀ i k, Bm i k ∈ IntermediateField.adjoin ℚ_[l] {z}) → ∃ r : Γ →₀ ℚ_[l], (r.sum fun _ a => a) = 0 ∧ (r.sum fun γ a => a • P₀ γ⁻¹) = Bm ∧
    ∀ Y : Matrix (I0 i₀) (I0 i₀) (Kb l), Y.trace = 0 → (r.sum fun γ a => a • (P₀ γ * Y * P₀ γ⁻¹)) = ε • Y
def JointDensityStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀) (i₀ : Fin g) (t : Tor l (T0 l g)) (cj : Kb l ≃ₐ[ℚ_[l]] Kb l) (P₀ : D.FoxRepresentationKernel →* Matrix (I0 i₀) (I0 i₀) (Kb l)), IsSupportedAtOneLetter i₀ t → cj (t.1 (Pi.single (i₀, true) 1)) * t.1 (Pi.single (i₀, true) 1) = 1 →
  IsGenericTorsionCharacter D t → (∀ γ : D.FoxRepresentationKernel, P₀ γ = VanishingCocycleActionMatrix D (i₀, true) γ t ∧ dag cj (P₀ γ) * P₀ γ = 1) → JointlyDense (t.1 (Pi.single (i₀, true) 1)) P₀
def PureFirstTerms : Prop := ∀ (l g : ℕ) [Fact l.Prime] (i₀ : Fin g) (Γ Q : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Fintype Q] (z : Kb l)
    (P₀ : Γ →* Matrix (I0 i₀) (I0 i₀) (Kb l)) (de : Γ → Q → Kb l) (Y : Γ → J g → Matrix (I0 i₀) (I0 i₀) (Kb l)) (w : Γ → I0 i₀ → Kb l), Continuous P₀ → ContinuousOn de {γ | P₀ γ = 1} → ContinuousOn Y {γ | P₀ γ = 1} →
  ContinuousOn w {γ | P₀ γ = 1} → JointlyDense z P₀ → (∀ γ, P₀ γ = 1 → (∀ b, (Y γ b).trace = 0) ∧ (∀ i, w γ i ∈ IntermediateField.adjoin ℚ_[l] {z}) ∧
    (∀ δ, P₀ δ = 1 → de (γ * δ) = de γ + de δ ∧ Y (γ * δ) = Y γ + Y δ ∧ w (γ * δ) = w γ + w δ) ∧
    ∀ δ, de (δ * γ * δ⁻¹) = de γ ∧ (∀ b, Y (δ * γ * δ⁻¹) b = P₀ δ * Y γ b * P₀ δ⁻¹) ∧ w (δ * γ * δ⁻¹) = w γ ᵥ* P₀ δ⁻¹) → ∀ γ, P₀ γ = 1 →
  (∀ n : ℕ, 1 ≤ n → ∃ (j : ℕ) (γ' : Γ), P₀ γ' = 1 ∧ de γ' = 0 ∧ w γ' = 0 ∧ (n : Kb l) • Y γ' = (l : Kb l) ^ j • Y γ) ∧
    (w γ ≠ 0 → ∀ i, ∃ (j : ℕ) (γ' : Γ), P₀ γ' = 1 ∧ de γ' = 0 ∧ Y γ' = 0 ∧ w γ' = Pi.single i ((l : Kb l) ^ j))
def IsNonsplit {l g : ℕ} [Fact l.Prime] {F G : Type} [Group F] [TopologicalSpace F] [Group G] (α : G →* MulAut F) (ab : F → T0 l g) (t : Tor l (T0 l g)) : Prop :=
  ∃ γ : G, (∀ a, ab (α γ a) = ab a) ∧ (∀ z ∈ TwistedContinuousCocycles₂ ab t, ∀ u : F, t.1 (ab u) = 1 → z (α γ u) = z u) ∧ ∃ z ∈ TwistedContinuousCocycles₂ ab t, ∃ f : F, z (α γ f) ≠ z f
def JointDensityGenusGeThreeStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∃ f ∈ BoundedTorsionFunctionAlgebra l (T0 l g), f ≠ 0 ∧ ∀ t : Tor l (T0 l g), f t ≠ 0 → D.StableSubmoduleDichotomy t
def AuxiliaryProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ t : Tor l (T0 l g), D.StableSubmoduleDichotomy t → IsNonsplit α ab t
def JointDensityKernel : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), HasNonScalarCornerOnLine D → ∀ f ∈ BoundedTorsionFunctionAlgebra l (T0 l g), f ≠ 0 → ∃ (e : T0 l g →+ ℤ_[l]) (y : T0 l g) (s : Tor l ℤ_[l]), e y = 1 ∧ IsGenericTorsionCharacter D (pb e 1 s) ∧ f (pb e 1 s) ≠ 0
def SecondAuxiliaryProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab →
  ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → D.X → 4 ≤ g → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ) (φ : MulAut F → A ≃ₐ[Kb l] A)
    (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) (z : I0 i₀ → F → A) (c : MulAut F → I0 i₀ → A), IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → BasicCocyclesAndCorner U x ab t m i₀ φ P z c → IsGenericTorsionCharacter D t → IsNonsplit α ab t → K2o U α ab t φ P c
def JointDensityAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∀ (g : ℕ) (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → HasNonInnerOpenSubaction l α
def JointDensityConclusion : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (α : G →* MulAut F) (Fr : G → ℕ → Prop), IsFrobeniusFrame l α Fr → ∃ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U) (g : ℕ) (x : J g → U), IsOpen (U : Set F) ∧ IsOpen (H : Set G) ∧
  (∀ (h : H) (u : U), (β h u : F) = α h u) ∧ 4 ≤ g ∧ IsPresented l U x {surfaceWord g} ∧ B.PureGroupConclusion l U H β
def JointDensityReduction : Prop := ChartMatrixIdentities → AuxiliaryStatementSeven → AuxiliaryStatementTwentySeven → MapOfEqualTraces → JointDensityStatement
def JointDensityNonvanishingReduction : Prop := FactorFibresProperty → FactorFibreProperty → AugmentationIdealRepresentationProperty → SaturatedInvariantQuotientProperty → LineDerivativeStepFirst → JointDensityGenusGeThreeStep
def JointDensityStepReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → TwistedCocycleSpaceProperty → TwistedClassesSpanEigenspace → AuxiliaryProposition
def JointDensityKernelReduction : Prop := LatticeBoundedFunctionThirdProperty → TorsionCharFiberFinite → GenericPadicVectorAvoidance → LineDerivativeStepFirst → LineDerivativeStepThird → EqualTracePairs → JointDensityKernel
def JointDensityConclusionReduction₂ : Prop := FrobeniusActionClosureProperties → AuxiliaryStatementTen → SecondAuxiliaryStatement₂ → TwistedCocycleSpaceProperty → ChartMatrixIdentities → RootOfUnityValueProperty → CyclotomicUniformizerExists → DegreeOneSimilitude → DualNumberProjection → DualNumberJetDuality → LowDegreeJets → FirstAuxiliaryGroupStatement → GroupAuxiliaryProposition → JointDensityStatement → PureFirstTerms → SecondAuxiliaryProposition
def JointDensityAuxiliaryReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → NonScalarCornerFirst → FrobeniusFrameProperty → PresentedGroupAutomorphisms → ExtensionFrame → NonScalarCornerFourth → NonScalarCornerFifth → JointDensityAuxiliary
def JointDensityConclusionReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusFrameProperty → CocycleModelProperty → JointDensityAuxiliary → NonScalarCornerFirst → NonScalarCornerSixth → JointDensityGenusGeThreeStep → AuxiliaryProposition → JointDensityKernel → SymplecticBasisOfGenerators → GenericityIndependentOfGenerators → CompletedSurfaceAlgebraExists → TruncatedMagnusAlgebra → AuxiliaryPrimeStatement₂ →
  GroupAuxiliaryProposition → SecondAuxiliaryProposition → FaithfulCocycleSeparation → FaithfulCocycleGroupStatement → JointDensityConclusion


end PadicSections.G.OuterAction₂
