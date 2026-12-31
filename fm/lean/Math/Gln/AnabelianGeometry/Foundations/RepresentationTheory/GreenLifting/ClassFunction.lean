import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem LClass_holds : LClass := by
  intro k _ G _ m t U x g
  unfold tf
  congr 3
  have h : ((U (x * g * x⁻¹)).1 : Matrix (Fin m) (Fin m) k)
      = (U x).1 * (U g).1 * ((U x)⁻¹).1 := by
    simp [map_mul, map_inv, Units.val_mul]
  rw [h, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj (U x) _

end GreenBrauerCharacters
end G
end PadicSections
