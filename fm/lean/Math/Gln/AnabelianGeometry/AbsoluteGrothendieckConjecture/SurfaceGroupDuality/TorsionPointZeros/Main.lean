import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.ZeroProportion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.MaximalNorm

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros

theorem torsionZerosProportionBound_prime (p : ℕ) [Fact p.Prime] : TorsionZerosProportionBound p :=
  ⟨fun d f m0 hf0 hfle => card_torsion_zeros_mul_prime_pow_le p d f m0 hf0 hfle,
    fun L ι f hL hf h0 => AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem.as_max p L ι f hL hf h0⟩

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
