import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Orbits
import Gln.AbelianVarieties.UniformBounds.RelativeMain

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Hecke

theorem orbitInputs : OrbitInputs :=
  ⟨AndrePinkZannierTheory.words, AndrePinkZannierTheory.andrePinkZannier, SiegelZilberPinkAssembly.goodLevelExists_of_open ⟨⟩, SiegelZilberPinkAssembly.siegelSpace_lemma_16 ⟨⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
