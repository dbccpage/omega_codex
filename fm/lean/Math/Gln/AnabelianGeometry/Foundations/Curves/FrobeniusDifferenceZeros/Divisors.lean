import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusDifferenceZeros.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochZeroDivisor
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.FiniteZeros
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Discreteness

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open B

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem place_valuation_const_eq_one₁₁ (V : HPlace ka K) (c : ka) (hc : c ≠ 0) :
    V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 := PolynomialEvaluationMembership.const_mem V.1 c
  have h2 := PolynomialEvaluationMembership.const_mem V.1 c⁻¹
  have hu : IsUnit (⟨algebraMap ka K c, h1⟩ : V.1) :=
    IsUnit.of_mul_eq_one ⟨algebraMap ka K c⁻¹, h2⟩
      (Subtype.ext (by simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]; rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (V.1.valuation_eq_one_iff _).mp hu

theorem exists_principal_divisor (hF : IsFunField ka K) {f : K} (hf : f ≠ 0) :
    ∃ D : HDiv ka K, IsDivOf ka K f D := by
  classical
  choose t ht hn using fun V => (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).1
  choose n hnV using fun V => hn V f hf
  have hval1 : ∀ V : HPlace ka K, V.1.valuation f = 1 → n V = 0 := by
    intro V h1
    have e : V.1.valuation (t V) ^ (n V) = V.1.valuation (t V) ^ (0 : ℤ) := by
      rw [zpow_zero, ← h1, hnV V]
    exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V (ht V) e
  have hsupp : {V | n V ≠ 0} ⊆ {V : HPlace ka K | V.1.valuation f < 1} ∪
      {V : HPlace ka K | V.1.valuation f⁻¹ < 1} := by
    intro V hV
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc
    apply hV
    apply hval1
    refine le_antisymm ?_ hc.1
    by_contra h
    push_neg at h
    have := one_lt_mul_of_lt_of_le' h hc.2
    rw [← map_mul, mul_inv_cancel₀ hf, map_one] at this
    exact lt_irrefl _ this
  have hfin : (Function.support n).Finite := by
    by_cases halg : IsAlgebraic ka f
    · obtain ⟨c, rfl⟩ := hF.2.2 f halg
      have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
      refine Set.finite_empty.subset ?_
      intro V hV
      exact hV (hval1 V (place_valuation_const_eq_one₁₁ V c hc))
    · have hxi : Transcendental ka f⁻¹ := fun h => halg (IsAlgebraic.inv_iff.1 h)
      exact ((finite_zeros_of_transcendental hF halg).union (finite_zeros_of_transcendental hF hxi)).subset hsupp
  refine ⟨Finsupp.ofSupportFinite n hfin, fun V s hs => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, hnV V, valuation_eq_of_isUnif₂₀ (ht V) hs]

end OpenSubgroupUniqueness
end G
end PadicSections
