import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.SimplePoint
import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.etaleComponentOfUnobstructedDescent_holds : ArtinGalois.Fam.EtaleComponentOfUnobstructedDescent := by
  unfold ArtinGalois.Fam.EtaleComponentOfUnobstructedDescent
  intro hfin het hred hdesc huni hud hF h62
  unfold ArtinGalois.Fam.SimplePointEtaleOverBase
  intro B D c H C hC b L _ _ y hs hyp
  exact ArtinGaloisProofs.f6_63v.core C hC hfin het hred hdesc huni hud hF h62 b L y hs hyp
