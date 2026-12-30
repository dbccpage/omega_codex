import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.ChangeOfCoordinates
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.ChangeOfCoordinates
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.yLeftCol_holds : ArtinGalois.EllipticWhittakerLocal.YLeftCol := by
  unfold ArtinGalois.EllipticWhittakerLocal.YLeftCol
  intro F k _ _ _ _ _
  unfold ArtinGalois.EllipticWhittakerLocal.LeftColSt
  intro G m r' h2r Q j l hrj hjn hl y cc Ψ M
  exact ArtinGaloisProofs.LeftColumnCoordinates.leftCol_main Q hl (Nat.succ_pos l) h2r hrj hjn y cc Ψ M
