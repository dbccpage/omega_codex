import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.PPartDeterminant
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.NilpotentPPart

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem LpRed_holds : LpRed := by
  intro p _ k _ _ _ G _ _ _ m t U hdvd
  obtain ⟨φ, N, hne, hφ⟩ := GroupElementPrimePart.exists_partAwayFromIdempotent p hdvd
  refine ⟨φ.range, hne, φ.rangeRestrict, fun g => ?_⟩
  obtain ⟨z, hg, hc, hz⟩ := hφ g
  have h1 : U g = U (φ g) * U z := by rw [← map_mul, ← hg]
  have hnil : IsNilpotent (((U z).1 : Matrix (Fin m) (Fin m) k) - 1) := by
    refine ⟨p ^ N, ?_⟩
    have hpoly : ((X : k[X]) - 1) ^ p ^ N = X ^ p ^ N - 1 := by
      simpa using sub_pow_char_pow (X : k[X]) (1 : k[X]) N (p := p)
    have h2 := congrArg (aeval ((U z).1 : Matrix (Fin m) (Fin m) k)) hpoly
    simp only [map_pow, map_sub, aeval_X, map_one] at h2
    rw [h2, ← Units.val_pow_eq_pow_val, ← map_pow, hz, map_one, Units.val_one, sub_self]
  have key : ((U g).1 : Matrix (Fin m) (Fin m) k).charpoly
      = ((U (φ g)).1 : Matrix (Fin m) (Fin m) k).charpoly := by
    rw [h1, Units.val_mul]
    exact UnipotentCharpolyDeterminant.charpoly_mul_unip _ _ (hc.map U).units_val hnil
  show ((((U g).1 : Matrix (Fin m) (Fin m) k).charpoly.roots).map t).sum
    = ((((U (φ g)).1 : Matrix (Fin m) (Fin m) k).charpoly.roots).map t).sum
  rw [key]

end GreenBrauerCharacters
end G
end PadicSections
