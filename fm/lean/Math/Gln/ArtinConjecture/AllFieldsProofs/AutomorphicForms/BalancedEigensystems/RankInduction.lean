import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.GradedInduction
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def ParBAll : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ), 0 < N → ∀ σ : Finset ℕ, BalancedEigensystemUpperBound E N σ

theorem parBAll_of (hS : BalancedInductionStep) (hT : BalancedTopDegree) : ParBAll := by
  intro E _ _ N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN σ
    have hstep : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ :=
      hS E N (fun N' hN' h0 σ' => ih N' hN' h0 σ')
    by_cases h : ∃ j ∈ σ, 0 < j ∧ j < N
    · exact hstep σ h
    · exact (hT E N hN hstep).1 σ h

end ArtinAllFieldsProofs.P3_11
