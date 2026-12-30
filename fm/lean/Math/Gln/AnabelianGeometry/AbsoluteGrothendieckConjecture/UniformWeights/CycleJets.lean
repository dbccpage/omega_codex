import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PolynomialFunctionAlgebra {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) : Subalgebra ℂ_[p] (V → ℂ_[p]) :=
  Algebra.adjoin ℂ_[p] (Set.range φ)
def IsLeafJetFunctional {V : Type} [Group V] [TopologicalSpace V] {m : ℕ} (φ : Fin m → V → ℂ_[p]) (j : ℕ) (f : V → ℂ_[p]) : Prop :=
  Continuous f ∧ (∀ y : V, (fun v : V => f (v * y) - f v) ∈ PolynomialFunctionAlgebra p φ) ∧
    ∀ l : List V, l.length = j → ∀ y : V, dif l (fun z : V => f (z * y) - f z) = 0
def J1 {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ (m : ℕ) (φ : Fin m → V → ℂ_[p]) (w : Fin m → ℤ),
    LinearIndependent ℂ_[p] φ → (∀ i : Fin m, w i ≠ 0 ∧ φ i ∈ HomsOfWeight₂ p ρ V (w i)) → ∀ j : ℕ,
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∃ hK : actionPreservesSubgroup p ρ H V,
      ∀ f : V → ℂ_[p], IsLeafJetFunctional p φ j f → f ∈ Submodule.span ℂ_[p] {f' : V → ℂ_[p] | IsLeafJetFunctional p φ j f' ∧ ∃ k : ℤ,
        ∀ (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H), (fun v : V => ((σ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) • f' ⟨ρ σ v, (hK σ hσ v).2 v.2⟩ -
          cyclotomicCharPow p σ k * f' v) ∈ PolynomialFunctionAlgebra p φ}
abbrev c1 : ActionCondition₂ p := fun _ _ _ _ _ ρ => J1 p ρ

def Ind_Cut : Prop := ∀ (V : Type) [Group V] (m : ℕ) (φ : Fin m → V → ℂ_[p]),
    (∀ (i : Fin m) (u v : V), φ i (u * v) = φ i u + φ i v) → LinearIndependent ℂ_[p] φ →
    ∀ P : MvPolynomial (Fin m) ℂ_[p], (∀ v : V, MvPolynomial.eval (fun i : Fin m => φ i v) P = 0) → P = 0

end
end AbsoluteGrothendieck.UniformWeights
