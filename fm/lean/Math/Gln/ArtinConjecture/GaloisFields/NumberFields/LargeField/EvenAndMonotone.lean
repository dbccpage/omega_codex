import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.EvenDegree
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Monotone

set_option autoImplicit false

noncomputable section
open ArtinGalois.Data DworkFamily.St

theorem ArtinGalois.BNodes6.i9Even_holds : ArtinGalois.BNodes6.I9Even := by
  unfold ArtinGalois.BNodes6.I9Even ArtinGalois.BNodes6.ForAllDataUpToNine
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9
  exact ArtinGaloisProofs.EvenDegree.even d9

theorem ArtinGalois.BNodes6.i9Mono_holds : ArtinGalois.BNodes6.I9Mono := by
  unfold ArtinGalois.BNodes6.I9Mono ArtinGalois.BNodes6.ForAllDataUpToNine
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 m' t' ht
  have : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
  have : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
  have : FiniteDimensional ℚ d1.Q' := d1.fdQ
  have h0 : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := by unfold I7.frakKPlus; infer_instance
  have hF : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.EvenDegree.tower_props d9.tower h0 d9.m le_rfl).2
  obtain ⟨hle, hfd⟩ := ArtinGaloisProofs.EvenDegree.tower_props ht hF m' le_rfl
  exact ArtinGaloisProofs.EvenDegree.large_mono d8 hle d9.large
