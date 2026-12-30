import Gln.ArtinConjecture.GaloisFields.LieTheory.ChevalleyEilenberg.DifferentialOnBasis
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix

theorem ArtinGalois.HarmonicFormComparison.chevalleyEilenbergMinorFormula_holds : ArtinGalois.HarmonicFormComparison.ChevalleyEilenbergMinorFormula := by
  unfold ArtinGalois.HarmonicFormComparison.ChevalleyEilenbergMinorFormula
  intro _ B D j _ U n β hβ X ℓ x
  have hE := ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion.isArchimedeanExtension_triv D j
  have key := ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion.expandK D j (ArtinGaloisProofs.drd.cA D j hE β hβ ℓ x)
    (fun Y hY => by rw [ArtinGaloisProofs.drd.cA_apply_eq_chevalleyEilenbergValue]; exact ArtinGaloisProofs.drd.chevalleyEilenbergValue_eq_zero_of_compact_arg D j hE β hβ Y hY ℓ x) X
  rw [ArtinGaloisProofs.drd.cA_apply_eq_chevalleyEilenbergValue] at key
  rw [key]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [ArtinGaloisProofs.drd.cA_apply_eq_chevalleyEilenbergValue, smul_eq_mul, ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion.chevalleyEilenberg_basis_eq_sum D j hβ Q.1 Q.2 ℓ x]
