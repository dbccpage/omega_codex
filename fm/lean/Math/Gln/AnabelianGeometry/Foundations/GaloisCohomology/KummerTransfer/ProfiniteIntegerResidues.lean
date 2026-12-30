import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

namespace PadicSections
namespace G
namespace ProfiniteIntResidues

theorem profiniteInteger_residue_of_dvd (a : ProfiniteInteger) (m n : ℕ+) (h : (m : ℕ) ∣ n) : a.1 m = ((a.1 n).val : ZMod m) := by
  have hc := a.2 m n h
  rw [← hc, ZMod.castHom_apply, ZMod.cast_eq_val]

end ProfiniteIntResidues
end G
end PadicSections
