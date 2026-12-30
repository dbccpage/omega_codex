import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Modules
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Units

namespace ArtinSoluble.R.Slice

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.Graphs)

@[reducible] noncomputable def Graphs.mods : X.LagrangianModules where
  𝓛 := C.𝓛
  act_mem hL hQ g _ hv := C.act_mem hL hQ g hv
  pull_mem hL hQ h _ hv := C.pull_mem hL hQ h hv
  Unit t L Q y J := IsUnit (X.DL t L Q y J)
  exists_chart s u := (C.exists_chart s u).imp fun _ h => h.1
  unit_bot s u := by rw [← C.laws.specialise_layerKuriharaNumber _ s bot_le]; exact u.map _
  unit_map s h u := by rwa [C.layerKuriharaNumber_map_placesEmb _ s h]
  unit_up s l hL hI u := Cube.isUnit_kuriharaNumber_of_isUnit_base C.laws s l hL hI u
  𝓛_shrink := C.𝓛_shrink
  finrank_le := C.finrank_le
  relabel := C.M.relabel
  reduces := C.reduces

end ArtinSoluble.R.Slice
