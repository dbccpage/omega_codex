import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem cmpQCofH_holds : ArtinGalois.Fam.CmpQCofH := by
  intro h B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  obtain ⟨c0, hc⟩ := h B D c W0 hN hS n χ f φ h1 h2 h3 h4 h5 h6 πU hπ
  refine ⟨c0, fun cc hcc o M _ _ σ hσ => ?_⟩
  obtain ⟨U', Uw, hP, hU, hi⟩ := hc cc hcc o M σ hσ
  refine ⟨U', Uw, hP, hU, fun i => ?_⟩
  obtain ⟨e, a1, a2, a3, a4, a5, a6, -⟩ := hi i
  exact ⟨e, a1, a2, a3, a4, a5, a6⟩

end ArtinGalois.Fam
