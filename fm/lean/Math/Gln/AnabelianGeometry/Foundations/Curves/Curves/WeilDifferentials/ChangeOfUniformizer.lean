import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.ResidueStatements

universe u

namespace PadicSections
namespace K

open B

section
variable {k : Type u} [Field k]

theorem laurent_order_nonneg_of_coeff_neg_eq_zero {a : LaurentSeries k} (h : ∀ n : ℤ, n < 0 → a.coeff n = 0)
    (ha : a ≠ 0) : 0 ≤ a.order := by
  by_contra hlt
  exact (HahnSeries.coeff_order_eq_zero.not.2 ha) (h _ (not_le.1 hlt))

theorem laurent_order_add_eq_zero_of_mul_eq_one {a b : LaurentSeries k} (hab : a * b = 1) :
    a.order + b.order = 0 := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have h := HahnSeries.order_mul_of_ne_zero (x := a) (y := b)
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 ha0) (HahnSeries.leadingCoeff_ne_zero.2 hb0))
  rw [hab, HahnSeries.order_one] at h
  exact h.symm

theorem laurent_coeff_neg_eq_zero_of_order_eq_zero {a : LaurentSeries k} (h : a.order = 0) :
    ∀ n : ℤ, n < 0 → a.coeff n = 0 :=
  fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h]; exact hn)

theorem laurentResidueMulDeriv_X₂ (a : LaurentSeries k) :
    PadicSections.V.LaurentResidueMulDeriv a PadicSections.V.LaurentSeriesX = a.coeff (-1) := by
  unfold PadicSections.V.LaurentResidueMulDeriv PadicSections.V.LaurentSeriesX
  rw [finsum_eq_single _ (1 : ℤ)]
  · simp
  · intro n hn
    simp [hn]

theorem laurentResidueMulDeriv_single₂ (m : ℤ) (b : LaurentSeries k) :
    PadicSections.V.LaurentResidueMulDeriv (HahnSeries.single m 1) b = ((-m : ℤ) : k) * b.coeff (-m) := by
  unfold PadicSections.V.LaurentResidueMulDeriv
  rw [finsum_eq_single _ (-m)]
  · simp
  · intro n hn
    have : -n ≠ m := by omega
    simp [this]

theorem laurent_coeff_single_one_mul (m j : ℤ) (x : LaurentSeries k) :
    (HahnSeries.single m (1 : k) * x).coeff j = x.coeff (j - m) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := x) (a := j - m) (b := m)
  rw [show j - m + m = j by ring, one_mul] at h
  exact h

end

theorem uniformizer_differential_unit : UniformizerDifferentialUnit.{u} := by
  intro k F _ _ _ _ _ hrank V r t φ hexp hr t' ht'
  obtain ⟨ht, hφt, hreg⟩ := hexp
  have hX : (PadicSections.V.LaurentSeriesX : LaurentSeries k) = HahnSeries.single 1 1 := rfl
  have t0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have t'0 : t' ≠ 0 := fun h => Voc_unif_ne_zero V ht' (by rw [h, map_zero])
  have hpow : ∀ m : ℤ, φ (t ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, hφt, hX, ← RatFunc.single_zpow]
  have hDt : KaehlerDifferential.D k F t ≠ 0 := by
    intro h0
    have h1 := hr (t ^ (-1 : ℤ)) t
    rw [h0, smul_zero, map_zero, hφt, laurentResidueMulDeriv_X₂, hpow] at h1
    simp at h1
  obtain ⟨w, hw⟩ := (finrank_eq_one_iff_of_nonzero' _ hDt).1 hrank (KaehlerDifferential.D k F t')
  refine ⟨w, hw.symm, ?_⟩
  have key : ∀ m : ℤ, (φ w).coeff (-1 - m) = ((-m : ℤ) : k) * (φ t').coeff (-m) := by
    intro m
    have h1 := hr (t ^ m) t'
    rw [← hw, smul_smul, hr, hφt, laurentResidueMulDeriv_X₂, map_mul, hpow, laurentResidueMulDeriv_single₂,
      laurent_coeff_single_one_mul] at h1
    rw [← h1]
  have hvt : V.1.valuation t = V.1.valuation t' := le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)
  have hq1 : t' / t * (t / t') = 1 := by field_simp
  have hq2 : t * (t' / t) = t' := by field_simp
  have huu : φ (t' / t) * φ (t / t') = 1 := by rw [← map_mul, hq1, map_one]
  have hu : ∀ n : ℤ, n < 0 → (φ (t' / t)).coeff n = 0 :=
    (hreg _).1 (le_of_eq (by rw [map_div₀, ← hvt, div_self (Voc_unif_ne_zero V ht)]))
  have hu' : ∀ n : ℤ, n < 0 → (φ (t / t')).coeff n = 0 :=
    (hreg _).1 (le_of_eq (by rw [map_div₀, hvt, div_self (Voc_unif_ne_zero V ht')]))
  have hord := laurent_order_add_eq_zero_of_mul_eq_one huu
  have ho1 := laurent_order_nonneg_of_coeff_neg_eq_zero hu (left_ne_zero_of_mul_eq_one huu)
  have ho2 := laurent_order_nonneg_of_coeff_neg_eq_zero hu' (right_ne_zero_of_mul_eq_one huu)
  have hu0 : (φ (t' / t)).order = 0 := by omega
  have hc0 : (φ (t' / t)).coeff 0 ≠ 0 := by
    rw [← hu0]; exact HahnSeries.coeff_order_eq_zero.not.2 (left_ne_zero_of_mul_eq_one huu)
  have ht'e : φ t' = HahnSeries.single 1 1 * φ (t' / t) := by
    rw [← hX, ← hφt, ← map_mul, hq2]
  have hder : ∀ j : ℤ, (φ w).coeff j = ((j + 1 : ℤ) : k) * (φ (t' / t)).coeff j := by
    intro j
    have h1 := key (-1 - j)
    rw [show -1 - (-1 - j) = j by ring, ht'e, laurent_coeff_single_one_mul,
      show -(-1 - j) - 1 = j by ring, show -(-1 - j) = j + 1 by ring] at h1
    exact h1
  have hw1 : ∀ n : ℤ, n < 0 → (φ w).coeff n = 0 := fun n hn => by rw [hder, hu n hn, mul_zero]
  have hw0c : (φ w).coeff 0 ≠ 0 := by rw [hder]; simpa using hc0
  have hφw0 : φ w ≠ 0 := fun h => hw0c (by rw [h]; rfl)
  have hw0 : w ≠ 0 := fun h => hφw0 (by rw [h, map_zero])
  have howz : (φ w).order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hw0c) (laurent_order_nonneg_of_coeff_neg_eq_zero hw1 hφw0)
  have hww : φ w * φ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  have hoi : (φ w⁻¹).order = 0 := by have := laurent_order_add_eq_zero_of_mul_eq_one hww; omega
  have hv1 : V.1.valuation w ≤ 1 := (hreg w).2 hw1
  have hv2 : V.1.valuation w⁻¹ ≤ 1 := (hreg w⁻¹).2 (laurent_coeff_neg_eq_zero_of_order_eq_zero hoi)
  have hprod : V.1.valuation w * V.1.valuation w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  refine le_antisymm hv1 ?_
  calc (1 : _) = V.1.valuation w * V.1.valuation w⁻¹ := hprod.symm
    _ ≤ V.1.valuation w := mul_le_of_le_one_right' hv2

end K
end PadicSections
