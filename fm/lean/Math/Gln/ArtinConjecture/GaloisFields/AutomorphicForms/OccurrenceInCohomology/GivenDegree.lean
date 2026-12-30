import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.FromComparisons
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OccurrenceInDegree

theorem tens_nontrivial {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (h : ∀ i, Nontrivial (M i)) : Nontrivial (⨂[ℂ] i, M i) := by
  let b := fun i => Module.Basis.ofVectorSpace ℂ (M i)
  haveI := fun i => (b i).index_nonempty
  haveI := fun i => h i
  exact nontrivial_of_ne _ _ ((Basis.piTensorProduct b).ne_zero (fun i => Classical.arbitrary _))

end ArtinGaloisProofs.OccurrenceInDegree

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence in
theorem ArtinGalois.CuspidalOccurrence.occurrenceInLowestDegreeOfSome_holds : ArtinGalois.CuspidalOccurrence.OccurrenceInLowestDegreeOfSome := by
  intro hO hC hLE hFX hBS hBW hIn B D lam V _ _ σ hsig U Uw S f A hn hLev hSph hSat hwt hψ
  have hS : S.Finite := hLev.2.1
  have hocc := hO hIn D lam σ hsig U Uw S f A hn hLev hSph hSat hwt hψ
  obtain ⟨wt, hσ⟩ := hBS D lam σ hsig
  obtain ⟨f', hn', -, hSph', hag, hreg⟩ := hBW D lam f hn hSph hwt
  choose σw hloc using hLE D f hn hSph
  obtain ⟨e, -⟩ := (hC hIn D wt σ hσ U Uw S f A hn hS hLev hSph ⟨f', hSph', hag, hreg⟩ hSat hocc).2 σw hloc
  have hne := hFX D U Uw S f hn σw hLev hSph hloc hψ
  have ht : Nontrivial (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)) :=
    ArtinGaloisProofs.OccurrenceInDegree.tens_nontrivial (fun w => Submodule.nontrivial_iff_ne_bot.2 (hne w))
  intro h0
  have hG : Nontrivial (GeneralisedHeckeEigenspace₂ D U σ S A D.β) := e.toEquiv.nontrivial
  exact Submodule.nontrivial_iff_ne_bot.1 hG h0
