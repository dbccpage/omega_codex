import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Cuspidality.InfinitesimalCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

namespace GeneralLinearForms.MainStatements₂.Cusps2
open CuspA
theorem free : Free := ⟨fun _ _ => torus_inj, fun _ E N _ _ _ _ _ _ _ _ _ p c => Cuspidal.PrimeDeg.cases E N p c Cuspidal.s_burnside⟩
theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K :=
  ⟨meanSquare g, powers g, infinity g, fun _ _ _ _ e => ⟨infinityAlong g e, anyExtension g e fun P => ((infinityAlong g e).of_induce P).1⟩,
    fun _ _ _ _ _ e => galois g e, fun _ N _ _ _ _ _ _ _ e => inGalois g e N⟩
end GeneralLinearForms.MainStatements₂.Cusps2
