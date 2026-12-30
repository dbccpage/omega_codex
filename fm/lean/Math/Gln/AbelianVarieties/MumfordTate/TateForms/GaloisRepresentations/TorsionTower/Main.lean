import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.Base
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.Curve
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

theorem torsionTower_galois_holds : @GalStmt .wide := galois_of_nonempty_towers fun _ _ _ _ _ _ K h a b _ => h.cover K a b

end MumfordTateTateForms.LG
