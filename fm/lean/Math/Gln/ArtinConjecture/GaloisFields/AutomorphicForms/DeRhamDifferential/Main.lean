import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.RationalEquivariance
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem ArtinGalois.HarmonicFormComparison.dRd_holds : ArtinGalois.HarmonicFormComparison.DRd := by
  unfold ArtinGalois.HarmonicFormComparison.DRd
  intro B D j wt V _ _ σ ρi hW hE U Uw S _
  haveI : FiniteDimensional ℂ V := by
    obtain ⟨l, e, _, _⟩ := hW
    exact LinearEquiv.finiteDimensional e.symm
  refine ⟨fun n => Rep.ofHom ((ArtinGaloisProofs.drd.dL D j hE U n).intertwiningMap_of_isIntertwiningMap
    (ArtinGalois.HarmonicFormComparison.DifferentialFormsRep D j ρi U n) (ArtinGalois.HarmonicFormComparison.DifferentialFormsRep D j ρi U (n + 1)) fun g v => ArtinGaloisProofs.drd.dL_differentialFormsRep_comm D j hE U n g v),
    fun n ω X x ℓ => ?_⟩
  exact ArtinGaloisProofs.drd.dual_apply_dL_eq_ceR D j hE U n ω X x ℓ
