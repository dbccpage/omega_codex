import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.GlobalParameter

namespace GeneralLinearForms.Twisted

theorem s_par : St_par := fun wr M h K N _ _ _ _ _ _ D m r cr => by
  obtain ⟨G⟩ := Par.exists_global M h.rules D
  obtain ⟨φ, γ, tφ, eφ⟩ := G.sys m r cr
  exact ⟨γ, (M.aut K γ).2 ⟨φ, tφ⟩, fun Y hY => by simpa [eφ] using ((h.rules K).2.2.1.dim _ _ _ tφ hY).2.symm, G.exact wr h.well r tφ eφ⟩

end GeneralLinearForms.Twisted
