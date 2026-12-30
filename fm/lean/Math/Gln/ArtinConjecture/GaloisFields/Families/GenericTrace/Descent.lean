import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ResidueFieldDescent
set_option autoImplicit false

theorem ArtinGalois.Fam.F8t_gen.p_Desc_holds : ArtinGalois.Fam.F8t_gen.P_Desc := by
  unfold ArtinGalois.Fam.F8t_gen.P_Desc
  intro R _ _ A' _ _ _ P _ ρ hρ g z ζ hg H
  exact ArtinGaloisProofs.GenericTraceDescent.main R A' P ρ hρ g z ζ hg H
