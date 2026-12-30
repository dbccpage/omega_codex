import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.RatioRootOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem place_eq_of_overPt {k : Type} [Field k] (x : Option k) (V V' : HPlace k (RatFunc k))
    (h : OverPt x V) (h' : OverPt x V') : V = V' := by
  obtain ⟨o, rfl⟩ := RatFuncValuations.pl_surjective₃ V
  obtain ⟨o', rfl⟩ := RatFuncValuations.pl_surjective₃ V'
  rw [overPt_iff_eq_pointToPlace] at h h'
  rw [h, h']

theorem rootOfUnity_eq_of_residueOrZero_eq {L : Type} [Field L] (A : ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField A) p] {m : ℕ} (hm : ¬ p ∣ m) (hm1 : 1 ≤ m) {ξ1 ξ2 : L}
    (h1 : ξ1 ^ m = 1) (h2 : ξ2 ^ m = 1) (he : residueOrZero A ξ1 = residueOrZero A ξ2) : ξ1 = ξ2 := by
  have hv : ∀ ξ : L, ξ ^ m = 1 → A.valuation ξ = 1 := fun ξ hξ =>
    eq_one_of_pow_eq_one_of_linearOrdered (by omega : m ≠ 0) (by rw [← map_pow, hξ, map_one])
  have h20 : ξ2 ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h2; exact zero_ne_one h2
  set ξ := ξ1 / ξ2 with hξ
  have hξm : ξ ^ m = 1 := by rw [div_pow, h1, h2, div_one]
  have hξv := hv ξ hξm
  have hm1' : ∀ ξ' : L, A.valuation ξ' = 1 → ξ' ∈ A := fun ξ' h => mem_of_valuation_eq_one A h
  have hrξ : residueOrZero A ξ = 1 := by
    rw [hξ, div_eq_mul_inv]
    rw [residueOrZero_mul₂ A (hm1' _ (hv _ h1)) (hm1' _ (valuation_inv_eq_one A (hv _ h2))),
      residueOrZero_inv A (hv _ h2), he, mul_inv_cancel₀ (residueOrZero_ne_zero A (hv _ h2))]
  by_contra hne
  have hξ1 : ξ ≠ 1 := by
    intro h; apply hne; have : ξ1 = ξ * ξ2 := by rw [hξ, div_mul_cancel₀ _ h20]
    rw [this, h, one_mul]
  have hsum : ∑ i ∈ Finset.range m, ξ ^ i = 0 := by
    have := geom_sum_mul ξ m
    rw [hξm, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hξ1)
  have hterm : ∀ i ∈ Finset.range m, A.valuation (ξ ^ i - 1) < 1 := by
    intro i _
    rw [← residueOrZero_eq_iff A (pow_mem (hm1' _ hξv) i) (one_mem A), residueOrZero_pow A (hm1' _ hξv),
      residueOrZero_one₂, hrξ, one_pow]
  have hlt : A.valuation (∑ i ∈ Finset.range m, (ξ ^ i - 1)) < 1 :=
    Valuation.map_sum_lt _ one_ne_zero hterm
  rw [Finset.sum_sub_distrib, hsum, zero_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Valuation.map_neg] at hlt
  have hres : IsLocalRing.residue A (m : A) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    simpa using hlt
  rw [map_natCast, CharP.cast_eq_zero_iff _ p] at hres
  exact hm hres

end HR
end G
end PadicSections
