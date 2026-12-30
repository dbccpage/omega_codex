import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
def HasHodgeTateMetabelianJets (ρ : H0 →* MulAut F) : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → ∀ j : ℕ,
  Spd p ρ {f : F → ℂ_[p] | IsJetFunctional p V j f}
def NonzeroWeightPolynomials (ρ : H0 →* MulAut F) (V : Subgroup F) : Subalgebra ℂ_[p] (V → ℂ_[p]) :=
  Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | ∃ k : ℤ, k ≠ 0 ∧ φ ∈ HomsOfWeight₂ p ρ V k}
def IsLeafJetFunctional₂ (ρ : H0 →* MulAut F) (V : Subgroup F) (j : ℕ) (f : V → ℂ_[p]) : Prop :=
  Continuous f ∧ (∀ y : V, (fun v : V => f (v * y) - f v) ∈ NonzeroWeightPolynomials p ρ V) ∧
    ∀ l : List V, l.length = j → ∀ y : V, dif l (fun z : V => f (z * y) - f z) = 0
def J0 (ρ : H0 →* MulAut F) : Prop := ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ j : ℕ,
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∃ hK : actionPreservesSubgroup p ρ H V,
    ∀ f : V → ℂ_[p], IsLeafJetFunctional₂ p ρ V j f → f ∈ Submodule.span ℂ_[p] {f' : V → ℂ_[p] | IsLeafJetFunctional₂ p ρ V j f' ∧ ∃ k : ℤ,
      ∀ (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H), (fun v : V => f' ⟨ρ σ v, (hK σ hσ v).2 v.2⟩ -
        cyclotomicCharPow p σ k * ((σ : padicInertiaSubgroup p) • f' v)) ∈ NonzeroWeightPolynomials p ρ V}
end

end
end AbsoluteGrothendieck.UniformWeights
