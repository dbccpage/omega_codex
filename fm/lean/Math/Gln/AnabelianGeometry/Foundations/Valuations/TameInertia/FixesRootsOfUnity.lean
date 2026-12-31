import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem mem_valuationSubring_of_pow_eq_one (W : ValuationSubring A) {x : A} {m : ℕ} (hm : m ≠ 0)
    (hx : x ^ m = 1) : x ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff]
  by_contra h
  push Not at h
  have : 1 < W.valuation x ^ m := one_lt_pow₀ h hm
  rw [← map_pow, hx, map_one] at this
  exact lt_irrefl _ this

theorem inert_fix_root {τ : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hτ : IsInertiaElement τ W)
    {m : ℕ} (hm : m ≠ 0) (hv : W.valuation (m : A) = 1) {ζ : A} (hζ : ζ ^ m = 1) :
    τ ζ = ζ := by
  have hz0 : ζ ≠ 0 := by rintro rfl; simp [hm] at hζ
  set ξ := τ ζ * ζ⁻¹ with hξ
  have hξm : ξ ^ m = 1 := by
    rw [hξ, mul_pow, ← map_pow, hζ, map_one, inv_pow, hζ, inv_one, one_mul]
  by_contra hne
  have hξ1 : ξ ≠ 1 := by
    intro h1
    apply hne
    have := congrArg (· * ζ) h1
    simpa [hξ, mul_assoc, inv_mul_cancel₀ hz0] using this
  have hζW : ζ ∈ W := mem_valuationSubring_of_pow_eq_one W hm hζ
  have hξW : ξ ∈ W := mem_valuationSubring_of_pow_eq_one W hm hξm
  have hvz : W.valuation ζ = 1 := by
    have h1 : W.valuation ζ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hζW
    have h2 : W.valuation ζ⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (by
      have : ζ⁻¹ = ζ ^ (m - 1) := by
        rw [eq_comm, ← mul_right_inj' hz0, mul_inv_cancel₀ hz0, ← pow_succ',
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), hζ]
      rw [this]; exact W.pow_mem hζW _)
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hz0))] at h2
    exact le_antisymm h1 h2
  have hlt : W.valuation (ξ - 1) < 1 := by
    have e : τ ζ - ζ = ζ * (ξ - 1) := by
      rw [hξ]; field_simp
    have := hτ.2 ζ hζW
    rwa [e, map_mul, hvz, one_mul] at this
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
    refine W.neg_mem _ (W.sum_mem fun i _ => W.sum_mem fun j _ => W.pow_mem hξW _)
  have hcv : W.valuation c ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hcW
  have : W.valuation (m : A) < 1 := by
    rw [hmc, map_mul]
    calc W.valuation (ξ - 1) * W.valuation c ≤ W.valuation (ξ - 1) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hv] at this
  exact lt_irrefl _ this

theorem valuation_natCast_prime_pow_eq_one (W : ValuationSubring A) {p r : ℕ} [hp : Fact p.Prime] [CharP A p]
    (hr : r.Prime) (hrp : r ≠ p) (N : ℕ) : W.valuation ((r ^ N : ℕ) : A) = 1 := by
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp.out hr).mp hd).symm
  have h1 : (r : A) ^ (p - 1) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one hr0
    have := congrArg (ZMod.castHom (dvd_refl p) A) this
    simpa using this
  have hle : ∀ n : ℕ, W.valuation ((n : ℕ) : A) ≤ 1 := fun n =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (natCast_mem W n)
  have hp2 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have hv : W.valuation (r : A) = 1 := by
    refine le_antisymm (hle r) ?_
    by_contra hlt
    push Not at hlt
    have : W.valuation ((r : A) ^ (p - 1)) < 1 := by
      rw [map_pow]; exact pow_lt_one₀ zero_le hlt (by omega)
    rw [h1, map_one] at this
    exact lt_irrefl _ this
  rw [Nat.cast_pow, map_pow, hv, one_pow]

end G
end PadicSections
