import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FixesRootsOfUnity

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuation_natCast_eq_one_of_not_dvd₂ (W : ValuationSubring A) {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    {N : ℕ} (hpN : ¬ p ∣ N) : W.valuation (N : A) = 1 := by
  have hr0 : (N : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpN
  have h1 : (N : A) ^ (p - 1) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one hr0
    have := congrArg (ZMod.castHom (dvd_refl p) A) this
    simpa using this
  have hp2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).mpr (natCast_mem W N)) ?_
  by_contra hlt
  push Not at hlt
  have : W.valuation ((N : A) ^ (p - 1)) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hlt (by omega)
  rw [h1, map_one] at this
  exact lt_irrefl _ this

theorem root_of_unity_eq_one_of_valuation_natCast_eq_one (W : ValuationSubring A) {m : ℕ} (hv : W.valuation (m : A) = 1)
    {ξ : A} (hξm : ξ ^ m = 1) (hlt : W.valuation (ξ - 1) < 1) : ξ = 1 := by
  by_contra hξ1
  have hm : m ≠ 0 := by rintro rfl; simp at hv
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

theorem inertia_fixes_root_of_fixed_unit {p : ℕ} [Fact p.Prime] [CharP A p] {W : ValuationSubring A}
    {g : GaloisClosureAutGroup E A} (hg : IsInertiaElement g W) {u : A} (hu : u ∈ W) (hu' : u⁻¹ ∈ W) (hu0 : u ≠ 0)
    (hgu : g u = u) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) {y : A} (hy : y ^ N = u) :
    g y = y := by
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hy; exact hu0 hy.symm
  have hvu : W.valuation u = 1 := by
    have h1 : W.valuation u ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hu
    have h2 : W.valuation u⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hu'
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hu0))] at h2
    exact le_antisymm h1 h2
  have hvy : W.valuation y = 1 := by
    have hp : W.valuation y ^ N = 1 := by rw [← map_pow, hy, hvu]
    exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).mp hp
  have hyW : y ∈ W := (ValuationSubring.valuation_le_one_iff _ _).mp hvy.le
  set ξ := g y * y⁻¹ with hξ
  have hξm : ξ ^ N = 1 := by
    rw [hξ, mul_pow, ← map_pow, hy, hgu, inv_pow, hy, mul_inv_cancel₀ hu0]
  have hlt : W.valuation (ξ - 1) < 1 := by
    have e : g y - y = y * (ξ - 1) := by rw [hξ]; field_simp
    have := hg.2 y hyW
    rwa [e, map_mul, hvy, one_mul] at this
  have h1 := root_of_unity_eq_one_of_valuation_natCast_eq_one W (valuation_natCast_eq_one_of_not_dvd₂ W hpN) hξm hlt
  have := congrArg (· * y) h1
  simpa [hξ, mul_assoc, inv_mul_cancel₀ hy0] using this

end G
end PadicSections
