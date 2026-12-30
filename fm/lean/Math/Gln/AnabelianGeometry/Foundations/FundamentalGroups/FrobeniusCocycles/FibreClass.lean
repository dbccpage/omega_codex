import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Eigenspaces
namespace PadicSections.G.Kal
open B MultiplicityOne₂ FrattiniFrame Matrix Polynomial
variable {l g : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
def IsFibreClass (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (f : F) (m : J g → Kb l) : Prop := ∀ z ∈ TwistedContinuousCocycles₂ ab t, z f = (fun i => z (x i)) ⬝ᵥ m
def FibreClassCocycleProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ t f, (∃ m, IsFibreClass x ab t f m) ∧ ∀ m, IsFibreClass x ab t f m → dd t ⬝ᵥ m = t.1 (ab f) - 1 ∧
  ∀ m', IsFibreClass x ab t f m' ↔ m' - m ∈ Submodule.span (Kb l) {ct t}
def AbelianCoverHomologyDecomposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ (A : Subgroup (Tor l (T0 l g))) [Finite A] (U : Subgroup F), (∀ f, f ∈ U ↔ ∀ t ∈ A, t.1 (ab f) = 1) →
  ∀ g' (x' : J g' → U) ab', IsSurfacePresentation₂ l x' ab' → ∃ e : (J g' → Kb l) ≃ₗ[Kb l] ((t : A) → DotProductKernelQuotient t.1), ∀ (u : U) (t : A) (m : DotProductKernel t.1), IsFibreClass x ab t.1 u m.1 →
    e (fun i => algebraMap ℤ_[l] _ (ab' u i)) t = Submodule.Quotient.mk m
def K0 {G : Type} [Group G] (α : G →* MulAut F) (ab : F → T0 l g) : Prop :=
  ∀ γ, (∀ f, ab (α γ f) = ab f) → ∀ t, t ≠ 1 → IsCocycleDeterminant ab t (α γ) 1
def OpenSubgroupActionCondition (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] (α : G →* MulAut F) : Prop :=
  ∀ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U), IsOpen (U : Set F) → IsOpen (H : Set G) → (∀ h u, (β h u : F) = α h u) →
    ∀ g (x : J g → U) (ab : U → T0 l g), IsSurfacePresentation₂ l x ab → K0 β ab
def AuxiliaryStatementTwentyFour : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (U : Subgroup F) [U.Normal] g (x : J g → U) ab, 2 ≤ g → IsSurfacePresentation₂ l x ab → ∀ (θ : MulAut F) (η : MulAut U), Continuous θ → (∀ u, (η u : F) = θ u) →
  (∀ u, ab (η u) = ab u) → (∀ t, t ≠ 1 → IsCocycleDeterminant ab t η 1) → ∀ (f : F) (z : U), (z : F) = θ f * f⁻¹ → ab z = 0
def FrattiniStepProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → OpenSubgroupActionCondition l α → ∀ g (x : J g → F) ab, 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ γ, (∀ f, ab (α γ f) = ab f) →
  ∀ g' (x' : J g' → frattiniSeries₂ F l 1) ab', IsSurfacePresentation₂ l x' ab' → ∀ u u' : frattiniSeries₂ F l 1, (u' : F) = α γ u → ab' u' = ab' u
def FibreClassThirdStep : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → OpenSubgroupActionCondition l α → ∀ g (x : J g → F) ab, 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ γ, (∀ f, ab (α γ f) = ab f) → α γ = 1
def AuxiliaryStatementFour : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → ∀ g (x : J g → F) ab, 2 ≤ g → IsSurfacePresentation₂ l x ab → ∃ γ, (∀ f, ab (α γ f) = ab f) ∧ α γ ≠ 1
def TwistedClassesSpanEigenspace : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ t, D.StableSubmoduleDichotomy t → ∀ (U : Subgroup F), (∀ f, f ∈ U ↔ t.1 (ab f) = 1) → ∀ g' (x' : J g' → U) ab', IsSurfacePresentation₂ l x' ab' →
  ∀ f ∉ U, DotProductKernel t ≤ Submodule.span (Kb l) {m | ∃ γ, (∀ a, t.1 (ab (α γ a)) = t.1 (ab a)) ∧ (∀ u u' : U, (u' : F) = α γ u → ab' u' = ab' u) ∧ IsFibreClass x ab t (α γ f * f⁻¹) m}
def FibreClassCocycleReduction : Prop := TwistedCocycleSpaceProperty → FibreClassCocycleProperty
def AbelianCoverHomologyReduction : Prop := TwistedCocycleSpaceProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition
def AdjointDeterminantReduction : Prop := TwistedCocycleSpaceProperty → AuxiliaryStatementTwentyFour
def FibreClassFirstReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionWeights → FrobeniusFrameProperty → CocycleModelProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → AuxiliaryStatementTwentyFour → OtherWeightCocyclePrincipal → FunctionalEquationSecondStep → FrattiniStepProperty
def FibreClassThirdReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusFrameProperty → AuxiliaryStatementTwentyFour → FrattiniStepProperty → FibreClassThirdStep
def FibreClassFourthReduction : Prop := FrobeniusActionClosureProperties → FrobeniusActionWeights → DeepFrobeniusCentralizerIsPowerLimit → RankOneCentraliserCharpoly → ThreePrimesMatrixProperty → AuxiliaryStatementFour
def FibreClassWeightReduction : Prop := FrobeniusActionClosureProperties → FrobeniusActionWeights → FrobeniusFrameProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → OtherWeightCocyclePrincipal → TwistedClassesSpanEigenspace

end PadicSections.G.Kal
