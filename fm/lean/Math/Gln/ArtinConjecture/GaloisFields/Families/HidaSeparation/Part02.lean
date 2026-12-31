import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem qs2 : ApproximantValuesConverge := by
  unfold ApproximantValuesConverge
  intro _ hH _ _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s r hrs
  obtain ⟨f, hfe, hlim⟩ := hA.2.2.2.2.1
  refine (hlim s).congr' ?_
  filter_upwards [hrs, hfe] with n hn hfn
  obtain ⟨yn, hon, hrn⟩ := hn
  rw [hrn, ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hH.2.2.1 hfn.1 hfn.2 hon.2]
  rfl

end ArtinGaloisProofs.PointSeparation
