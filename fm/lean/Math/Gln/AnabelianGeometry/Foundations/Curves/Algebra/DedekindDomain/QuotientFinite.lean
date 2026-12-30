import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace V

theorem finite_quotient_of_isDedekindDomain_of_ne_bot (L A : Type*) [Field L] [CommRing A] [IsDedekindDomain A]
    [Algebra L A] [Algebra.FiniteType L A] (I : Ideal A) (hI : I ≠ ⊥) :
    Module.Finite L (A ⧸ I) := by
  have : Ring.KrullDimLE 0 (A ⧸ I) := Ring.krullDimLE_zero_iff.mpr fun J hJ => by
    have hP : (J.comap (Ideal.Quotient.mk I)).IsPrime := hJ.comap _
    have hP0 : J.comap (Ideal.Quotient.mk I) ≠ ⊥ := by
      intro h0
      apply hI
      rw [eq_bot_iff, ← h0]
      intro a ha
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact J.zero_mem
    have hM : (J.comap (Ideal.Quotient.mk I)).IsMaximal := hP.isMaximal hP0
    have : Algebra.IsIntegral A (A ⧸ I) :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId A (A ⧸ I)) Ideal.Quotient.mk_surjective
    exact CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap J hM
  have : IsArtinianRing (A ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact Module.finite_of_isArtinianRing L (A ⧸ I)

end V
end PadicSections
