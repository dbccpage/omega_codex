import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.InvariantForms
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.F8T_form

theorem n_join_holds : N_join := ArtinGaloisProofs.F8T_form.join

theorem pInv_holds : BaseChangeInvariant := ArtinGaloisProofs.F8T_form.invariant_baseChange

end ArtinGalois.Fam.F8T_form
