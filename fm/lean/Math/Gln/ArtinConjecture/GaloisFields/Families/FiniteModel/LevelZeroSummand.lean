import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
set_option autoImplicit false

theorem ArtinGalois.Fam.finModel0cS_holds : ArtinGalois.Fam.FinModel0cS := by
  unfold ArtinGalois.Fam.FinModel0cS
  intro hF hR h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hcase hE hn hu I hI hfin hcpl
  rcases hcase with hμ | hr
  · exact hF h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hμ hE hn hu I hI hfin hcpl
  · exact hR h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hr hE hn hu I hI hfin hcpl
