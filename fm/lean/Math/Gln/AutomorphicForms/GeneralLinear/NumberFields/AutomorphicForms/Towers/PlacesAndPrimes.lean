import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

theorem GeneralLinearForms.Link.R.placeOverPrimeBelowAndNorm_holds : GeneralLinearForms.Link.R.PlaceOverPrimeBelowAndNorm := fun k _ _ p _ hw _ hv =>
  (AutomorphicGLn.Input.mem_placesOver.1 (FormsAsCovers.Close.placesOver_eq (k := k) p ▸ hv)).trans (LanglandsGroupTheory.Forms.pnorm_of_mem hw).symm
