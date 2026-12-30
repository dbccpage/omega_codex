import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def ActsOnSecondHomologyBy₃ {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] (μ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ) (j : P →* E) (π : E →* (κ ≃ₐ[K] κ)) {g : ℕ} (a b : Fin g → P) : Prop :=
  Continuous μ ∧ ∀ (e : E) (c : P → P), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : P →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = (μ (π e) : ℤ_[p]ˣ) * om p a b l m
def ForallExtensionWithCharacterProperty (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → (((κ ≃ₐ[K] κ) →* ℤ_[p]ˣ) → Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] j π (a b : Fin g → P),
    p ≠ 2 → IsGaloisExtensionByGroup j π → 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → LayerCohomologyPowerIsMotivic p {{1}} j π → R p g K κ P E j π (ActsOnSecondHomologyBy₃ · j π a b)
def MultiplierWeightZeroOrOne : Prop := ForallExtensionWithCharacterProperty fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ∃ μ, h μ ∧ MotivicMarkedExtensions.X.IsTrivialOrChiOnInertia μ
def MultiplierLarge : Prop := ForallExtensionWithCharacterProperty fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ∀ μ, h μ → MotivicMarkedExtensions.X.DominatesAtConjugates μ
def OpenPartSuffices : Prop := ForallExtensionWithCharacterProperty fun p _ g K κ P _ _ _ _ _ _ _ j π h => ∀ μ ι, h μ → (∀ᶠ s in 𝓝 1, μ s = cy p K κ s) →
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P), IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π
def LA : Prop := ForallOrientationMotivesWeightsCurve fun _ m _ _ d => m → d
def MultiplierImplications : Prop := (ExtensionWeights → MultiplierWeightZeroOrOne) ∧ (MotivicMarkedExtensions.X.CompleteCurveWeights → MultiplierLarge) ∧ (LC → LocalExtensionStatement → OpenPartSuffices) ∧ (MultiplierWeightZeroOrOne → MultiplierLarge → MotivicMarkedExtensions.X.EtaNormClaim → OpenPartSuffices → LA) ∧ (C1 → LA → UnramifiedConsequence → InertiaActionStatement → G0 → NecessityAuxiliaryStatement → ClosedSurfaceCurveCriterion)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
