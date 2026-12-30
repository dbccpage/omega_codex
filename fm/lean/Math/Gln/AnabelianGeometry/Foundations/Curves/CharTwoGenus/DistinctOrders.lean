import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.DenominatorRoot

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem valuation_sum_smul_eq_zpow_of_distinct_orders (V : HPlace K Y) {t : Y} (ht : IsUnif V t) {ι : Type} (b : ι → Y) (e : ι → ℤ)
    (he : Function.Injective e) (hb : ∀ k, V.1.valuation (b k) = V.1.valuation t ^ e k)
    (s : Finset ι) (c : ι → K) (k0 : ι) (hk0 : k0 ∈ s) (hc0 : c k0 ≠ 0)
    (hmin : ∀ k ∈ s, c k ≠ 0 → e k0 ≤ e k) :
    V.1.valuation (∑ k ∈ s, c k • b k) = V.1.valuation t ^ e k0 := by
  classical
  have ht0 := Voc_unif_ne_zero V ht
  have hv : ∀ k, c k ≠ 0 → V.1.valuation (c k • b k) = V.1.valuation t ^ e k := by
    intro k hk
    rw [Algebra.smul_def, map_mul, place_valuation_const_eq_one V hk, one_mul, hb]
  rw [← Finset.add_sum_erase s _ hk0, Valuation.map_add_eq_of_lt_left, hv k0 hc0]
  rw [hv k0 hc0]
  refine Valuation.map_sum_lt _ (zpow_ne_zero _ ht0) fun k hk => ?_
  obtain ⟨hne, hks⟩ := Finset.mem_erase.1 hk
  by_cases hck : c k = 0
  · rw [hck, zero_smul, map_zero]; exact zero_lt_iff.2 (zpow_ne_zero _ ht0)
  · rw [hv k hck]
    have h1 := hmin k hks hck
    have h2 : e k0 ≠ e k := fun h => hne (he h).symm
    rw [← not_le]
    intro h3
    have := le_of_zpow_le_zpow_of_lt_one₃ ht0 ht.1 h3
    omega

theorem le_order_of_valuation_sum_smul_le (V : HPlace K Y) {t : Y} (ht : IsUnif V t) {ι : Type} (b : ι → Y) (e : ι → ℤ)
    (he : Function.Injective e) (hb : ∀ k, V.1.valuation (b k) = V.1.valuation t ^ e k)
    (s : Finset ι) (c : ι → K) (L : ℤ)
    (hL : V.1.valuation (∑ k ∈ s, c k • b k) ≤ V.1.valuation t ^ L) :
    ∀ k ∈ s, c k ≠ 0 → L ≤ e k := by
  classical
  intro k hk hck
  have hne : (s.filter fun k => c k ≠ 0).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, hck⟩⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ e hne
  obtain ⟨hk0s, hk0c⟩ := Finset.mem_filter.1 hk0
  have hm : ∀ k ∈ s, c k ≠ 0 → e k0 ≤ e k := fun k hk hc => hmin k (Finset.mem_filter.2 ⟨hk, hc⟩)
  rw [valuation_sum_smul_eq_zpow_of_distinct_orders V ht b e he hb s c k0 hk0s hk0c hm] at hL
  have := le_of_zpow_le_zpow_of_lt_one₃ (Voc_unif_ne_zero V ht) ht.1 hL
  exact this.trans (hm k hk hck)

theorem coeff_eq_zero_of_sum_smul_eq_zero_of_distinct_orders (V : HPlace K Y) {t : Y} (ht : IsUnif V t) {ι : Type} (b : ι → Y) (e : ι → ℤ)
    (he : Function.Injective e) (hb : ∀ k, V.1.valuation (b k) = V.1.valuation t ^ e k)
    (s : Finset ι) (c : ι → K) (h0 : ∑ k ∈ s, c k • b k = 0) : ∀ k ∈ s, c k = 0 := by
  classical
  intro k hk
  by_contra hck
  have hne : (s.filter fun k => c k ≠ 0).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, hck⟩⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ e hne
  obtain ⟨hk0s, hk0c⟩ := Finset.mem_filter.1 hk0
  have hm : ∀ k ∈ s, c k ≠ 0 → e k0 ≤ e k := fun k hk hc => hmin k (Finset.mem_filter.2 ⟨hk, hc⟩)
  have := valuation_sum_smul_eq_zpow_of_distinct_orders V ht b e he hb s c k0 hk0s hk0c hm
  rw [h0, map_zero] at this
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm

end G
end PadicSections
