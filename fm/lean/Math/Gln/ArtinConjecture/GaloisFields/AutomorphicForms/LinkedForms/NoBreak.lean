import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LinkedForms.SecondPlace

set_option autoImplicit false

open ArtinGalois.Data

theorem ArtinGalois.BNodes2.linkedFormNoBreak_holds : ArtinGalois.BNodes2.LinkedFormNoBreak := fun hB hst hLS p _ d1 d2 d3 d4 =>
  ArtinGaloisProofs.IrreducibilityTransfer₂.claims d4 hLS (fun H U r N => hB p d3.b d4.κ H U r N d4.pos) (hst p d1 d2 d3 d4)
