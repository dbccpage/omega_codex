import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem LRootPow_holds : LRootPow := by
  intro k _ _ G _ _ m U g x hx
  set A : Matrix (Fin m) (Fin m) k := (U g).1 with hAdef
  have hroot : A.charpoly.IsRoot x := (mem_roots (charpoly_monic A).ne_zero).1 hx
  have hs : x ∈ spectrum k A := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  have hp := spectrum.pow_image_subset A (Nat.card G) ⟨x, hs, rfl⟩
  have hA : A ^ Nat.card G = 1 := by
    rw [hAdef, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one']
    simp
  rw [hA] at hp
  by_contra hne
  apply (spectrum.mem_iff.1 hp)
  have hu : IsUnit (x ^ Nat.card G - 1) := (sub_ne_zero.2 hne).isUnit
  have := hu.map (algebraMap k (Matrix (Fin m) (Fin m) k))
  simpa [map_sub, map_one] using this

end GreenBrauerCharacters
end G
end PadicSections
