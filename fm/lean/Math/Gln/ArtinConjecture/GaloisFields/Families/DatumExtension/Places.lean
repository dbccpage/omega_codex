import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.CompositumPlace
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain

theorem ArtinGaloisProofs.rks_one.places_holds : ArtinGaloisProofs.rks_one.Places := by
  unfold ArtinGaloisProofs.rks_one.Places
  intro B F F' _ _ _ _ h v hD
  letI : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Free F F' := Module.Free.of_divisionRing F F'
  refine ⟨?_, fun v' hv' => ⟨ArtinGaloisProofs.PlacesOverExtension.norm_eq h hD hv', ArtinGaloisProofs.PlacesOverExtension.res_surj h hD hv',
    fun vt hvt => ArtinGaloisProofs.PlacesOverExtension.ex_top B h hv' vt hvt, ArtinGaloisProofs.PlacesOverExtension.val_ext h hD hv'⟩⟩
  rw [ArtinGaloisProofs.PlacesOverExtension.card_places_over₂ h hD, ← Module.finrank_mul_finrank ℚ F F', mul_comm]
