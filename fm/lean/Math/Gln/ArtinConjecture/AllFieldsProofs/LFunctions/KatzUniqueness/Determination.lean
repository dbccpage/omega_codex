import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzMeasureDetermination
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.U

theorem main : ArtinAllFieldsProofs.Z.U.HeadDeterminedJoin := by
  unfold ArtinAllFieldsProofs.Z.U.HeadDeterminedJoin
  intro hP hV hD _ hL p _ ι E _ _ ιE hE K _ _ _ S hS Θ Θ' h
  obtain ⟨hc, ht, htd⟩ := hP K S
  obtain ⟨lam, hlam, hcrit⟩ := hL p ι E ιE hE K S hS
  refine sub_eq_zero.1 (hD p (Gal K S) lam hlam (Θ - Θ') ?_)
  intro ε hε hn
  have hc' : Cont (lam * ε) := by
    exact Continuous.mul (f := fun g => (lam g : ℂ_[p])) (g := fun g => (ε g : ℂ_[p])) hlam hε
  obtain ⟨-, -, ha, hneg, -, -, -⟩ := hV p (Gal K S) (Gal K S) (lam * ε) hc'
  rw [sub_eq_add_neg, ha, hneg, h (lam * ε) _ hc' (hcrit ε hε hn), add_neg_cancel]

end ArtinAllFieldsLemmas.KatzMeasureDetermination

theorem ArtinAllFieldsProofs.Z.U.headDeterminedJoin_holds : ArtinAllFieldsProofs.Z.U.HeadDeterminedJoin :=
  ArtinAllFieldsLemmas.KatzMeasureDetermination.main
