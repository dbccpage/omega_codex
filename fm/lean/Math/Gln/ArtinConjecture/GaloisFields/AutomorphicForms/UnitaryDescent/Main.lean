import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.Construction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.TorsionFree
set_option autoImplicit false
open ArtinGalois.Data ArtinGalois.AutomorphyLiftingGlobalData

theorem ArtinGalois.GL.h_setup_holds : ArtinGalois.GL.H_setup := by
  unfold ArtinGalois.GL.H_setup
  intro _ _ hSI hNV hD hS hE
  exact ArtinGaloisProofs.UnitaryDescentSetup.setup_of (fun _ d2 _ => ArtinGaloisProofs.UnitaryDescentSetup.unr_k d2)
    (fun _ _ _ _ d3 _ w hw => ArtinGaloisProofs.UnitaryDescentSetup.prime_not_mem_sq_first_place d3 w hw)
    (fun _ _ _ _ d3 _ w hw => ArtinGaloisProofs.UnitaryDescentSetup.principalCongruenceSubgroup_torsionFree Fact.out (by have := d3.ge7; omega) (ArtinGaloisProofs.UnitaryDescentSetup.p_mem d3 d3.o1 hw)
      (ArtinGaloisProofs.UnitaryDescentSetup.prime_not_mem_sq_second_place d3 w hw))
    hSI hNV hD hS hE
