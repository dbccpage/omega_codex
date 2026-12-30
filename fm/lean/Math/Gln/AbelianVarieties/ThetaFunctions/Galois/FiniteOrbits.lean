import Gln.AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace FiniteGaloisOrbits.W.FiniteGaloisOrbits₂

open Five ThetaGeometricPoints Filter
variable {K : Fld} {M X : Type} [AddCommGroup M] {F : Set Qb} {U V : Subgroup (Gal K)} {S : Finset Qb}
  {g g' h h' : Gal K}

theorem orbit_finite (z : Qb) : (Set.range fun g : Gal K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite Qb).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : Qb →+* Qb).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end FiniteGaloisOrbits.W.FiniteGaloisOrbits₂
