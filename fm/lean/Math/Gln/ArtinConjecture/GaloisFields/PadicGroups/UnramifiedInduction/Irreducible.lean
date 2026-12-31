import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.ImaginaryExponents
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.unitary_unramified_induction_irreducible : ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesIrreducible := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.PrincipalSeriesIrreducible
  intro k _ _ w N _ e he χ hχ
  choose c hc using hχ
  choose s hs0 hsc using fun i => ArtinGaloisProofs.UnramifiedIrreducibility.char_eq w (hc i).1 (he i)
  exact ArtinGaloisProofs.UnramifiedIrreducibility.main_of w χ s hs0 fun i g y =>
    ArtinGaloisProofs.UnramifiedIrreducibility.act_eq w (χ i) (c i) (s i) (hc i).2 (hsc i) g y
