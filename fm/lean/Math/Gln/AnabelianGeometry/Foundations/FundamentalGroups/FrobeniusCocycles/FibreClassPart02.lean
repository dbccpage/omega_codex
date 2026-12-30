import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FibreClass
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
namespace PadicSections.G.Kal
open B MultiplicityOne₂ FrattiniFrame Matrix Polynomial
variable {l g : ℕ} [Fact l.Prime] {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
def ReachedInnerClasses {H : Type} [Group H] (β : H →* MulAut U) (ab : U → T0 l g) : Set (T0 l g) :=
  {u | ∃ γ τ, ab τ = u ∧ ∀ f, (τ * f * τ⁻¹)⁻¹ * β γ f ∈ ga U 2}
def SecondAuxiliaryStatement₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] g (x : J g → F) ab, 2 ≤ g → IsSurfacePresentation₂ l x ab → (∀ f, ab f = 0 ↔ f ∈ ga F 1) ∧ ∃ (d : ℕ) (k : F → Fin d → ℤ_[l])
    (br : T0 l g →ₗ[ℤ_[l]] T0 l g →ₗ[ℤ_[l]] Fin d → ℤ_[l]), ContinuousOn k (ga F 1) ∧ (∀ a ∈ ga F 1, (∀ b ∈ ga F 1, k (a * b) = k a + k b) ∧ (k a = 0 ↔ a ∈ ga F 2)) ∧
  (∀ a b, k (a * b * a⁻¹ * b⁻¹) = br (ab a) (ab b)) ∧ Function.Surjective (TensorProduct.lift br) ∧ Function.Injective br
def FibreClassAuxiliaryReduction : Prop := DegreeTwoCoordinates → SecondAuxiliaryStatement₂
def FibreClassAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] (β : H →* MulAut F), (Continuous fun q : H × F => β q.1 q.2) →
  ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∃ N : Submodule ℤ_[l] (T0 l g), (N : Set _) = ReachedInnerClasses β ab ∧ ∀ γ τ, ab τ ∈ N → ab (β γ τ) ∈ N
def FunctionalEquationAllGenerators : Prop := ∀ (l : ℕ) [Fact l.Prime] (g : ℕ), 3 ≤ g → ∀ (G G₀ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [T2Space G₀] (D : FoxMatrixLiftData l g G G₀), D.X → D.K1 → ∃ t : Tor l (T0 l g), t ≠ 1 ∧ ∀ t', Subgroup.zpowers t' = Subgroup.zpowers t → D.StableSubmoduleDichotomy t' ∧ ∀ b c : ℕ, Good (D.B t' (t' ^ b) (t' ^ c))
def InnerSpans : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    (D : FoxMatrixLiftData l g G' G), D.Fr = Fr → IsCompatibleFoxLift D α x ab → ∀ t, D.StableSubmoduleDichotomy t → (∀ b c : ℕ, Good (D.B t (t ^ b) (t ^ c))) → ∀ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U),
  (∀ f, f ∈ U ↔ t.1 (ab f) = 1) → (∀ γ, γ ∈ H ↔ ∀ a, t.1 (ab (α γ a)) = t.1 (ab a)) → (∀ h u, (β h u : F) = α h u) → ∀ g' (x' : J g' → U) ab', IsSurfacePresentation₂ l x' ab' →
  DotProductKernel t ≤ Submodule.span (Kb l) {m | ∃ u : U, ab' u ∈ ReachedInnerClasses β ab' ∧ IsFibreClass x ab t u m}
def LogarithmsNotProportional : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ρ : G →* Matrix ι ι ℤ_[l]), Continuous ρ → ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (ρ' : G →* Matrix ι' ι' ℤ_[l]) (w : Matrix ι' ι ℤ_[l]) (C : Set (Matrix ι ι ℤ_[l]))
    (N : Submodule ℤ_[l] (ι → ℤ_[l])) (p : Fin 3 → ℕ) (φ : Fin 3 → G), Function.Injective p → Fintype.card ι' < Fintype.card ι → w.rank = Fintype.card ι' →
  (∀ γ, w * ρ γ = ρ' γ * w) → (∀ c ∈ C, w * c = 0 ∧ ∀ γ, Commute c (ρ γ)) → (∀ y, w *ᵥ y = 0 → ∃ a : ℤ_[l], a ≠ 0 ∧
    a • y ∈ Submodule.span ℤ_[l] {z | ∃ c ∈ C, ∃ u ∈ N, z = c *ᵥ u}) → (∀ i, (p i).Prime ∧ IsCongruentOneModPow₂ 2 (ρ (φ i)) ∧ RootsHaveWeilWeight ((ρ (φ i)).map (algebraMap ℤ_[l] (Kb l))).charpoly (p i) 1 ∧
    (∃ z z' : ℤ, (ρ (φ i)).trace = z ∧ (ρ' (φ i)).trace = z') ∧ (ρ (φ i)).det ^ 2 = (p i : ℤ_[l]) ^ Fintype.card ι ∧ (ρ' (φ i)).det ^ 2 = (p i : ℤ_[l]) ^ Fintype.card ι') →
  ∃ (i : Fin 3) (A₀ A₁ : Matrix ι ι ℤ_[l]), IsMatrixLogarithm₂ (ρ (φ 0)) A₀ ∧ IsMatrixLogarithm₂ (ρ (φ i)) A₁ ∧ A₀.det ≠ 0 ∧ ∃ u ∈ N, LinearIndependent ℤ_[l] ![A₀ *ᵥ u, A₁ *ᵥ u]
def FibreClassActionCondition (l : ℕ) [Fact l.Prime] {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] (α : G →* MulAut F) : Prop :=
  ∃ (U : Subgroup F) (H : Subgroup G) (β : H →* MulAut U) (g : ℕ) (x : J g → U), IsOpen (U : Set F) ∧ IsOpen (H : Set G) ∧
    (∀ h u, (β h u : F) = α h u) ∧ 4 ≤ g ∧ IsPresented l U x {surfaceWord g} ∧ PureGroupHypothesis l g U x H β
def HypothesisKOfNonzeroClass : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (α : G →* MulAut F) Fr, IsFrobeniusFrame l α Fr → l ≠ 2 → ∀ g (x : J g → F) ab, 3 ≤ g → IsSurfacePresentation₂ l x ab → ¬ K0 α ab → FibreClassActionCondition l α
def Bd2Of : Prop := LatticeBoundedFunctionFourthProperty → LatticeBoundedFunctionThirdProperty → FunctionalEquationAuxiliary → CosetProjectionsInjectiveOrZero → MomentCurveGenericVector → TorsionCharFiberFinite → FunctionalEquationAllGenerators
def CoOf : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → SecondAuxiliaryStatement₂ → FibreClassAuxiliary → TwistedClassesSpanEigenspace → PowerEigenspaceRationalPoints → InnerSpans
def FibreClassAuxiliaryImplication : Prop := WeilWeightProperties → ThreePrimesMatrixProperty → LogarithmsNotProportional
def HypothesisKOfNonzeroClassReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusActionWeights → FrobeniusFrameProperty → CocycleModelProperty → TwistedCocycleSpaceProperty → FibreClassCocycleProperty → AbelianCoverHomologyDecomposition → FibreClassAuxiliary → FunctionalEquationAllGenerators → InnerSpans → LogarithmsNotProportional → HypothesisKOfNonzeroClass
def HypothesisKReduction : Prop := FrobeniusActionClosureProperties → FrameAutomorphismProperty → FrobeniusActionAuxiliary → FrobeniusFrameProperty → FibreClassThirdStep → AuxiliaryStatementFour → HypothesisKOfNonzeroClass → HypothesisKOnOpenSubgroup
end PadicSections.G.Kal
