import Gln.AbelianVarieties.ThetaFunctions.Ramification.InertiaField
import Gln.AbelianVarieties.ThetaFunctions.Places.Basic

namespace ThetaGeometricPoints.FrobeniusRootsOfUnity

open NumberField Five
variable {K : Fld}
variable [NumberField K] {w : FinitePrime₄ K}

theorem frob_mu (E : Emb w) {N q : ℕ} (hw : ¬ PlaceDivides₂ w N) {g : RingAut Qb} (hg : IsFrob E.e q g)
    {z : Qb} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.placeDivides_iff_dvd, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (ArithmeticLemmas.norm_root hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (ArithmeticLemmas.root_sep hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (Gal K) M}
end ThetaGeometricPoints.FrobeniusRootsOfUnity
