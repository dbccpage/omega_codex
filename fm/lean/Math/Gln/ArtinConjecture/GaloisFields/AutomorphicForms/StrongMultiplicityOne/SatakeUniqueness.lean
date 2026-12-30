import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.RestrictionOfSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeUniqueCuspForm
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

theorem satAll : (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → SatUAll := by
  intro hL hS K _ n φ hn hφ
  obtain ⟨ar, ε, r, hL⟩ := hL
  refine Filter.Eventually.of_forall fun w ψ hψ h0 a b ha hb => ?_
  obtain ⟨⟨V, hV⟩, -, hu⟩ := (hS K n φ hn hφ).1 ar ε r hL w
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (LocalCorrespondence.lf w)
  have hself : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
    Submodule.subset_span ⟨hφ.2, hφ.1, Filter.Eventually.of_forall fun _ _ h => h⟩
  exact (((hu V a hV).1 ⟨ψ, hψ, h0, ha⟩).2 Φ hΦ).symm.trans
    (((hu V b hV).1 ⟨φ, hself, hφ.1.ne, hb⟩).2 Φ hΦ)

end ArtinGaloisProofs.SatakeUniqueCuspForm

theorem ArtinGalois.HarmonicFormComparison.satUOf_holds : ArtinGalois.HarmonicFormComparison.SatUOf := by
  unfold ArtinGalois.HarmonicFormComparison.SatUOf
  exact ArtinGaloisProofs.SatakeUniqueCuspForm.satAll
