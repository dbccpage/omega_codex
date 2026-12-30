import Gln.ArtinConjecture.AllFields.Lifts.ChangeOfLevelDefs
import Gln.ArtinConjecture.AllFields.Lifts.TamePrimeDefs
import Gln.ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
namespace ArtinAllFields.GaloisLifts
open ArtinSoluble CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O]

structure Inputs (Pa : Patched E O) (Th : Theory E O) : Prop where
  imports : Pa.Imports
  gives : Pa.toEnds.Gives Th
  partI : Th.ComplexesTheorems
  partII : Th.BaseChangeTheorems
  partIII : Th.EisensteinDivisorTheorem
  modP : ModP Pa
  stable : GalStable Pa
  change : PointChange Pa
  tame : Tame Pa
  enters : Top.Enters Pa

variable (E) in
def Supplied : Prop := p ≠ 2 → ∃ (O : Type) (_ : CommRing O) (_ : IsCoef p O) (Pa : Patched E O) (Th : Theory E O), Inputs Pa Th

end ArtinAllFields.GaloisLifts
