import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeFamily.ReachedField

set_option autoImplicit false
noncomputable section

theorem ArtinGalois.ZV.baseChangeFamilyStatement_holds : ArtinGalois.ZV.BaseChangeFamilyStatement := by
  unfold ArtinGalois.ZV.BaseChangeFamilyStatement
  intro _ hOpen hTw hLW hEu hPP _
  unfold ArtinGalois.ZV.BaseChangeFamilyExists₂ ArtinGalois.ZV.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hOm hN hB X hX R
  obtain ⟨d, hd, hbc⟩ := hOpen J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hOm hN hB X hX R
  exact ArtinGaloisProofs.BaseChangeFamily.exists_isBaseChangeFamily hTw hLW hEu hPP hN hB X hX R hd hbc
