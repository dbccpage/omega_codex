import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

def TopInv : Prop := ForallSetups fun K _ _ N X => ∀ (α : X.ValuedDifferentialForm X.q') (γ : X.ValuedDifferentialForm X.q), X.Eqv true α → X.Eqv false γ →
  ∀ (g : GL (Fin N) K), ∀ x ∈ X.cone, ∀ a : FiniteAdelicGeneralLinear₂ K N,
    ((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) ^ ((N : ℂ) / 2) *
      X.top (X.act g x) (α (X.act g x) (iK K N g * a)) (γ (X.act g x) (iK K N g * a)) = X.top x (α x a) (γ x a)

def Rad : Prop := TopInv → Quo → ForallSetupsDomainsForms fun _ _ _ _ X D η' η =>
  (∀ A : X.ValuedDifferentialForm X.q, X.Eqv false A → ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    X.pair D η' A = ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out) ∂X.μ) ∧
  ∀ A : X.ValuedDifferentialForm X.q', X.Eqv true A → ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    X.pair D A η = ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out) ∂X.μ

def Cpt : Prop := TopInv → Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
  (∀ A : X.ValuedDifferentialForm X.q, X.Eqv false A → X.Exact false A →
    ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out) ∂X.μ = 0) ∧
  ∀ A : X.ValuedDifferentialForm X.q', X.Eqv true A → X.Exact true A →
    ∫ z in D, (ρ (Real.log (X.m z)) : ℂ) * X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out) ∂X.μ = 0

theorem stokes_quotient_of_split (hT : TopInv) (hR : Rad) (hC : Cpt) : StY := by
  intro hQ hQL K _ _ N X D η' η hD h' h
  refine ⟨fun A hA hE => ?_, fun A hA hE => ?_⟩
  · obtain ⟨ρ, hρ, hρc, e⟩ := (hR hT hQ K N X D η' η hD h' h).1 A hA
    rw [e]
    exact (hC hT hQ hQL K N X D η' η hD h' h ρ hρ hρc).1 A hA hE
  · obtain ⟨ρ, hρ, hρc, e⟩ := (hR hT hQ K N X D η' η hD h' h).2 A hA
    rw [e]
    exact (hC hT hQ hQL K N X D η' η hD h' h ρ hρ hρc).2 A hA hE

end ArtinGaloisProofs.SlabStokes
