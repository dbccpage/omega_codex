import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.FiniteOrderEmbedding
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem levelZero_finiteOrder_point_holds : ArtinGalois.Fam.LevelZeroPropertyOfLift := by
  intro _ h52 B D c W0 C hok hC χ f0 y hμ hδ hf hy i
  exact ArtinGaloisProofs.h0lvl0n.main h52 W0 hok C hC χ f0 y hμ hδ hf hy i

end ArtinGalois.Fam
