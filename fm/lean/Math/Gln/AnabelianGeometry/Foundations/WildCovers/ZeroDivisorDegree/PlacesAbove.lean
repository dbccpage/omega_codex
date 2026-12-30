import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RamificationIndex
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.InertiaDegree

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac PadicSections.H.LNormF_fin PadicSections.H.isTorsionFree_place_integralClosure

theorem placeOfPrimeAbove_injective (v1 v2 : HeightOneSpectrum (integralClosure P.1 F))
    (h : PadicSections.H.LNormE_Q P v1 = PadicSections.H.LNormE_Q P v2) : v1 = v2 := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← placeOver_valuation_lt_one_iff_mem P v1, ← placeOver_valuation_lt_one_iff_mem P v2, h]

theorem deg_placeOfPrimeAbove_eq_inertiaDeg (hres : ∀ a : F', a ∈ P.1 → ∃ c : K, P.1.valuation (a - algebraMap K F' c) < 1)
    (w : HeightOneSpectrum (integralClosure P.1 F)) :
    (PadicSections.H.LNormE_Q P w).deg = (IsLocalRing.maximalIdeal P.1).inertiaDeg' w.asIdeal := by
  have := PadicSections.H.LNormC_liesOver (O := P.1) w
  rw [Ideal.inertiaDeg'_algebraMap, placeOver_deg_eq_inertiaDegree P w hres]

theorem inertiaDeg_primeAbove_pos (w : HeightOneSpectrum (integralClosure P.1 F)) :
    0 < (IsLocalRing.maximalIdeal P.1).inertiaDeg' w.asIdeal := by
  have := PadicSections.H.LNormC_liesOver (O := P.1) w
  exact Ideal.inertiaDeg'_pos _ _

end
end Y
end PadicSections
