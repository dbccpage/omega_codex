import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem laurent_coeff_order_ne_zero {x : LaurentSeries k} (h : x ≠ 0) : x.coeff x.order ≠ 0 :=
  fun h0 => h (HahnSeries.coeff_order_eq_zero.1 h0)

theorem laurentExpansion_ne_zero (φ : F →ₐ[k] LaurentSeries k) {z : F} (hz : z ≠ 0) : φ z ≠ 0 :=
  (map_ne_zero_iff φ (RingHom.injective φ.toRingHom)).2 hz

theorem valuation_le_one_iff_order_nonneg (V : HPlace k F) (t : F) (φ : F →ₐ[k] LaurentSeries k)
    (hφ : IsLaurentExpansionAt V t φ) (z : F) (hz : z ≠ 0) :
    V.1.valuation z ≤ 1 ↔ 0 ≤ (φ z).order := by
  have hφz : φ z ≠ 0 := laurentExpansion_ne_zero φ hz
  rw [hφ.2.2 z]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact laurent_coeff_order_ne_zero hφz (h _ hlt)
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem order_expansion_eq_zero_of_valuation_eq_one (V : HPlace k F) (t : F) (φ : F →ₐ[k] LaurentSeries k)
    (hφ : IsLaurentExpansionAt V t φ) (z : F) (hz : V.1.valuation z = 1) : (φ z).order = 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (valuation_le_one_iff_order_nonneg V t φ hφ z hz0).1 hz.le
  have h2 := (valuation_le_one_iff_order_nonneg V t φ hφ z⁻¹ (inv_ne_zero hz0)).1 (by rw [map_inv₀, hz, inv_one])
  have hφz : φ z ≠ 0 := laurentExpansion_ne_zero φ hz0
  have hφz' : φ z⁻¹ ≠ 0 := laurentExpansion_ne_zero φ (inv_ne_zero hz0)
  have e : φ z * φ z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  have h3 := HahnSeries.order_mul hφz hφz'
  rw [e, HahnSeries.order_one] at h3
  omega

theorem order_expansion_eq_one_of_isUnif (V : HPlace k F) (t : F) (φ : F →ₐ[k] LaurentSeries k)
    (hφ : IsLaurentExpansionAt V t φ) (x : F) (hx : IsUnif V x) : (φ x).order = 1 := by
  have ht := hφ.1
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by
    intro h; have := h.2; exact (Voc_unif_ne_zero V h) (by simp))
  have hxt : V.1.valuation x = V.1.valuation t := le_antisymm (ht.2 x hx.1) (hx.2 t ht.1)
  have hu : V.1.valuation (x / t) = 1 := by
    rw [map_div₀, hxt, div_self (Voc_unif_ne_zero V ht)]
  have h0 := order_expansion_eq_zero_of_valuation_eq_one V t φ hφ (x / t) hu
  have e : φ x = φ (x / t) * φ t := by rw [← map_mul, div_mul_cancel₀ x ht0]
  have hxt0 : x / t ≠ 0 := by rintro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  rw [e, HahnSeries.order_mul (laurentExpansion_ne_zero φ hxt0)
    (laurentExpansion_ne_zero φ ht0), h0, hφ.2.1]
  simp [LaurentSeriesX]

theorem residue_smul_D_eq_zero_of_regular (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k)
    (hr : IsResidueMapAt V r) (f g : F) (hf : V.1.valuation f ≤ 1) (hg : V.1.valuation g ≤ 1) :
    r (f • KaehlerDifferential.D k F g) = 0 := by
  obtain ⟨t, φ, hφ, hres⟩ := hr
  rw [hres, LaurentResidueMulDeriv]
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  rcases lt_trichotomy n 0 with h | h | h
  · rw [(hφ.2.2 g).1 hg n h]; simp
  · subst h; simp
  · rw [(hφ.2.2 f).1 hf (-n) (by omega)]; simp

theorem residue_smul_D_ne_zero_of_simple_pole (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k)
    (hr : IsResidueMapAt V r) (x f : F) (hx : IsUnif V x) (hf : V.1.valuation (f * x) = 1) :
    r (f • KaehlerDifferential.D k F x) ≠ 0 := by
  obtain ⟨t, φ, hφ, hres⟩ := hr
  have hx1 := order_expansion_eq_one_of_isUnif V t φ hφ x hx
  have hx0 : x ≠ 0 := fun h => Voc_unif_ne_zero V hx (by rw [h, map_zero])
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hfx := order_expansion_eq_zero_of_valuation_eq_one V t φ hφ (f * x) hf
  rw [map_mul, HahnSeries.order_mul (laurentExpansion_ne_zero φ hf0)
    (laurentExpansion_ne_zero φ hx0), hx1] at hfx
  have hfo : (φ f).order = -1 := by omega
  rw [hres, LaurentResidueMulDeriv, finsum_eq_single _ 1]
  · have b1 : (φ x).coeff 1 ≠ 0 := by
      have := laurent_coeff_order_ne_zero (laurentExpansion_ne_zero φ hx0)
      rwa [hx1] at this
    have a1 : (φ f).coeff (-1) ≠ 0 := by
      have := laurent_coeff_order_ne_zero (laurentExpansion_ne_zero φ hf0)
      rwa [hfo] at this
    simp only [Int.cast_one, one_mul]
    exact mul_ne_zero b1 a1
  · intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hx1]; exact h)]; simp
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := φ f) (by rw [hfo]; omega)]; simp

end G
end PadicSections
