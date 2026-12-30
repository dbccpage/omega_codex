import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma

set_option autoImplicit false

open ArtinGalois.BNodes30 in
theorem ArtinGaloisProofs.RigidityModEta.rigUp_holds : ArtinGaloisProofs.RigidityModEta.RigUp := by
  unfold ArtinGaloisProofs.RigidityModEta.RigUp
  exact fun hC hB C h1 h2 h3 h4 h5 h6 h7 => hB C (hC C ⟨h1, h2, h3, h4, h5, h6⟩ h7)
