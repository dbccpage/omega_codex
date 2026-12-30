import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
def co (r : ℕ) (s₀ : ℂ) (E : ℂ → ℂ) : ℂ := iteratedDeriv r E s₀
def EntireOrderProperties : Prop := (∀ (E : ℂ → ℂ) s₀ (r : ℕ), Differentiable ℂ E → (co r s₀ E ≠ 0 → ∃ q : ℕ, q ≤ r ∧ analyticOrderAt E s₀ = q) ∧
    (analyticOrderAt E s₀ = r → co r s₀ E ≠ 0)) ∧
  (∀ (E E' : ℂ → ℂ) (c : ℂ) s₀ r, Differentiable ℂ E → Differentiable ℂ E' → co r s₀ (fun s => E s + c * E' s) = co r s₀ E + c * co r s₀ E') ∧
  (∀ s₀ t (Z a E : ℂ → ℂ) (x : ℝ) (p : ℕ), Pol s₀ t Z → Differentiable ℂ a → Differentiable ℂ E → (∀ s : ℂ, x < s.re → E s = Z s * a s) →
    analyticOrderAt a s₀ = p → ∃ q : ℕ, analyticOrderAt E s₀ = q ∧ (q : ℤ) + t ≤ p) ∧
  ∀ s₀ t (Z Z' : ℂ → ℂ) (x : ℝ) (c : ℂ), c ≠ 0 → (∀ s : ℂ, x < s.re → Z' s = c * Z s) → Pol s₀ t Z → Pol s₀ t Z'
def EntireFamilyProperties : Prop := (∀ (Y : Type) [TopologicalSpace Y] (E : Y → ℂ → ℂ), Continuous (Function.uncurry E) → (∀ y, Differentiable ℂ (E y)) →
    (∀ r s₀, Continuous fun y => co r s₀ (E y)) ∧
    ∀ [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (κ : Y → ℂ),
      Continuous κ → HasCompactSupport κ → Differentiable ℂ (fun s => ∫ y, κ y * E y s ∂ν) ∧
        ∀ r s₀, co r s₀ (fun s => ∫ y, κ y * E y s ∂ν) = ∫ y, κ y * co r s₀ (E y) ∂ν) ∧
  (∀ E : ℂ → ℂ → ℂ, Continuous (Function.uncurry E) → (∀ τ, Differentiable ℂ (E τ)) →
    (∀ R : ℝ, ∃ x : ℝ, ∀ s : ℂ, x < s.re → DifferentiableOn ℂ (E · s) (Metric.ball 0 R)) → ∀ r s₀, Differentiable ℂ fun τ => co r s₀ (E τ)) ∧
  ∀ (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (lam : Y → ℂ) (y₀ : Y), Continuous lam → lam y₀ ≠ 0 → ∃ U ∈ 𝓝 y₀, ∀ φ : Y → ℂ, Continuous φ → HasCompactSupport φ →
      (∀ y, ∃ r : ℝ, 0 ≤ r ∧ φ y = r) → (∀ y, φ y ≠ 0 → y ∈ U) → φ y₀ ≠ 0 → ∫ y, φ y * lam y ∂ν ≠ 0
def qT {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (i₀ : C.I) (T : ℝ) (τ : ℂ) (j : ℕ) : PP C := (i₀, T * Complex.I + τ * ((j : ℂ) + 1))
def AnalyticLocalTheorem : Prop := AllL fun 𝕜 _ C L => ∀ (S : BlockSystem L) (A B : List S.β) (m d : ℕ) (p : Fin (m + d + 1) → PP C) (p' : Fin m → PP C)
  (i₀ : C.I) (s₀ : ℂ), S.IsLanglandsOrdered A → S.IsLanglandsOrdered B → A.flatMap S.lay = List.ofFn p → B.flatMap S.lay = List.ofFn p' →
  ∃ (T : ℝ) (Φ : Tw 𝕜) (e : Fin (m + d + 1) → ℝ) (𝒞 : _) (lam : _), LocalRelationHypotheses C true p e 𝒞 lam ∧ ∀ W, LkO 𝒞 lam W →
    ∃ (e' : Fin m → ℝ) (𝒞' : _) (lam' : _), LocalRelationHypotheses C false p' e' 𝒞' lam' ∧ ∀ w, LkO 𝒞' lam' w →
      (∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge true α W) ∧ (∃ α, 0 ≤ α ∧ WhittakerWithSharpGauge false α w) ∧ ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 ≠ 0 ∧
        ∀ τ : ℝ, h τ ≠ 0 → Pol s₀ (S.tot A B s₀) (AdjacentRankRankinSelbergIntegral · W (characterPadding C (qT i₀ T τ) w (fun j => Φ j) d))
def DualSideImplication : Prop := EntireOrderProperties → TowerClosure₂ → TowerFunctionalEquation → DualTowerPoleOrders
def PeelImplication : Prop := EntireOrderProperties → EntireFamilyProperties → ContinuationParameterContinuity → TowerClosure₂ → TowerFunctionalEquation → FamilyClosure → Peel
def LocalTheoremImplication : Prop := EntireOrderProperties → TowerClosure₂ → PairFamilyClosureProperties → Peel → DualTowerPoleOrders → LocalTheoremPadded
def AnalyticLocalImplication : Prop := EntireOrderProperties → EntireFamilyProperties → ContinuationParameterContinuity → TowerClosure₂ → TowerFunctionalEquation → FamilyClosure → PairFamilyClosureProperties → TowersNotOrthogonalToDual → LocalTheoremPadded → AnalyticLocalTheorem
def GlobalPoleOrderImplication : Prop := EntireOrderProperties → PaddingTheorem → GlobalIntegralTranslates → LinkT → RealBlockData → ComplexBlockData → AnalyticLocalTheorem → TowerPoleOrdersAllFields
end FontaineMazurTheory.Z
