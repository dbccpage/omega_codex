import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections
namespace B

def SectionsUnramifiedLimitRigid : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 2 ≤ g →
  ∀ (k : Type) [Field k] [NumberField k] (S : Finset ℕ), p ∈ S →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (α : AbsGaloisGroup k →* MulAut F), (∀ γ, Continuous (α γ)) →
  ∀ (Y : Type) (pt : ℕ → Y), Function.Injective pt →
  ∀ c : ℕ → AbsGaloisGroup k → F, (∀ i, IsCocycle α (c i)) →
    UnrStage k S F α c → ContStage k F α c → SpecStage k S F α c Y pt → KummerTwistedSectionsFinitelyManyPoints k F α c →
  ∃ (c₀ : AbsGaloisGroup k → F) (α' : AbsGaloisGroup k →* MulAut F) (φ : ℕ → ℕ),
    IsCocycle α c₀ ∧ IsConjugatedByCocycle α α' c₀ ∧ StrictMono φ ∧
    (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
      ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, rel (c (φ i)) c₀ γ ∈ U) ∧
    (∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) ∧
    ¬ PureGroupConclusion p F (AbsGaloisGroup k) α'

def UnramifiedLimitRigidOfParts : Prop :=
  CocycleDiagonalLimit.{0, 0} → TwistClassClosed.{0, 0} → HermiteOpenSubgroupFiniteness → FrobeniusElementsDensity → SectionsUnramifiedLimitRigid

end B
end PadicSections
