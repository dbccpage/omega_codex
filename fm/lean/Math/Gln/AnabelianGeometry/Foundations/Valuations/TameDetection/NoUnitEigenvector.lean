import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FixesRootsOfUnity

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem rootOfUnity_eq_one_of_valuation_sub_one_lt_one (W : ValuationSubring A) {m : ℕ} (hm : m ≠ 0)
    (hv : W.valuation (m : A) = 1) {ξ : A} (hξm : ξ ^ m = 1)
    (hlt : W.valuation (ξ - 1) < 1) : ξ = 1 := by
  by_contra hξ1
  have hξW : ξ ∈ W := mem_valuationSubring_of_pow_eq_one W hm hξm
  have hsum : (∑ i ∈ Finset.range m, ξ ^ i) = 0 := by
    have := geom_sum_mul ξ m
    rw [hξm, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hξ1)
  set c : A := -∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, ξ ^ j with hc
  have hmc : (m : A) = (ξ - 1) * c := by
    have : (ξ - 1) * c = ∑ i ∈ Finset.range m, (1 - ξ ^ i) := by
      rw [hc, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, geom_sum_mul]; ring
    rw [this, Finset.sum_sub_distrib, hsum]; simp
  have hcW : c ∈ W := by
    rw [hc]
    exact W.neg_mem _ (W.sum_mem fun i _ => W.sum_mem fun j _ => W.pow_mem hξW _)
  have hcv : W.valuation c ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hcW
  have : W.valuation (m : A) < 1 := by
    rw [hmc, map_mul]
    calc W.valuation (ξ - 1) * W.valuation c ≤ W.valuation (ξ - 1) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hv] at this
  exact lt_irrefl _ this

theorem no_eigen {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W)
    {m : ℕ} (hm : m ≠ 0) (hv : W.valuation (m : A) = 1) {ω z : A} (hωm : ω ^ m = 1)
    (hz : W.valuation z = 1) (hgz : g z = ω * z) : ω = 1 := by
  have hzW : z ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hz.le
  have h := hg.2 z hzW
  have e : g z - z = (ω - 1) * z := by rw [hgz]; ring
  rw [e, map_mul, hz, mul_one] at h
  exact rootOfUnity_eq_one_of_valuation_sub_one_lt_one W hm hv hωm h

end G
end PadicSections
