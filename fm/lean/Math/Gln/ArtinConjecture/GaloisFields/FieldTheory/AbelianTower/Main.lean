import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.FieldConstruction
import Gln.ArtinConjecture.GaloisFields.FieldTheory.AbelianTower.PrimeDegreeSteps
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.GaloisTowerLayers.chainAb_holds : ArtinGalois.GaloisTowerLayers.ChainAb := by
  unfold ArtinGalois.GaloisTowerLayers.ChainAb
  intro k k' L K _ hS
  let _ : Algebra k k' := ArtinGalois.alg hS.le1
  have hfin : FiniteDimensional ℚ L := hS.fin
  have hQ : FiniteDimensional ℚ k' := ArtinGaloisProofs.chainAb.fd_of_le (hS.le2.trans hS.le3)
  have : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rfl)
  have hf : FiniteDimensional k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  have hr := ArtinGaloisProofs.chainAb.ab_refine _ k k' hS.le1 hf hQ hS.gal1 hS.ab rfl
  exact hr
