import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem MPertReg_ord {x : LaurentSeries k} (hx : x ≠ 0) :
    (∀ n : ℤ, n < 0 → x.coeff n = 0) ↔ 0 ≤ x.order := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact hx (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem MPertReg_loc (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k)
    (hr : IsResidueMapAt V r) (g t h : F) (ht : IsUnif V t)
    (hdg : dd (k := k) g = h • dd (k := k) t) (hh : V.1.valuation (t * h) ≤ 1) :
    V.1.valuation h ≤ 1 := by
  obtain ⟨t₀, φ, ⟨ht₀, hφt₀, hreg⟩, hres⟩ := hr
  have hX : (LaurentSeriesX : LaurentSeries k) ≠ 0 := by
    simp [LaurentSeriesX]
  have hXo : (LaurentSeriesX : LaurentSeries k).order = 1 := by
    simp [LaurentSeriesX]
  have ht₀0 : t₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hφt₀
    exact hX hφt₀.symm
  have hv_eq : V.1.valuation t = V.1.valuation t₀ :=
    le_antisymm (ht₀.2 t ht.1) (ht.2 t₀ ht₀.1)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv_eq
    exact ht₀0 ((Valuation.zero_iff _).1 hv_eq.symm)
  have hv0 : V.1.valuation t₀ ≠ 0 := (Valuation.ne_zero_iff _).2 ht₀0
  have hq1 : V.1.valuation (t / t₀) ≤ 1 := by
    rw [map_div₀, hv_eq, div_self hv0]
  have hq2 : V.1.valuation (t₀ / t) ≤ 1 := by
    rw [map_div₀, hv_eq, div_self hv0]
  have hne : ∀ f : F, f ≠ 0 → φ f ≠ 0 := fun f hf => (map_ne_zero φ).2 hf
  have hd1 : t / t₀ ≠ 0 := div_ne_zero ht0 ht₀0
  have hd2 : t₀ / t ≠ 0 := div_ne_zero ht₀0 ht0
  have ho1 := (MPertReg_ord (hne _ hd1)).1 ((hreg _).1 hq1)
  have ho2 := (MPertReg_ord (hne _ hd2)).1 ((hreg _).1 hq2)
  have hsum : (φ (t / t₀)).order + (φ (t₀ / t)).order = 0 := by
    rw [← HahnSeries.order_mul (hne _ hd1) (hne _ hd2), ← map_mul]
    have e : t / t₀ * (t₀ / t) = 1 := by field_simp
    rw [e, map_one, HahnSeries.order_one]
  have hot : (φ t).order = 1 := by
    have e1 : t = t / t₀ * t₀ := by field_simp
    rw [e1, map_mul, hφt₀, HahnSeries.order_mul (hne _ hd1) hX, hXo]
    omega
  have hct : ∀ n : ℤ, n ≤ 0 → (φ t).coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [hot]; omega)
  have hct1 : (φ t).coeff 1 ≠ 0 := by
    have : (φ t).coeff (φ t).order ≠ 0 := fun h0 => hne _ ht0 (HahnSeries.coeff_order_eq_zero.1 h0)
    rwa [hot] at this
  by_cases hh0 : h = 0
  · rw [hh0, map_zero]
    exact zero_le
  have jumpPattern_of_ne := (MPertReg_ord (hne _ (mul_ne_zero ht0 hh0))).1 ((hreg _).1 hh)
  rw [map_mul, HahnSeries.order_mul (hne _ ht0) (hne _ hh0), hot] at jumpPattern_of_ne
  have hch : ∀ m : ℤ, m < -1 → (φ h).coeff m = 0 := fun m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hr1 : r (dd (k := k) g) = 0 := by
    have := hres 1 g
    rw [one_smul] at this
    rw [this, LaurentResidueMulDeriv]
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [map_one, HahnSeries.coeff_one]
      simp [hn]
  have hr2 : r (h • dd (k := k) t) = (φ t).coeff 1 * (φ h).coeff (-1) := by
    rw [hres h t, LaurentResidueMulDeriv, finsum_eq_single _ 1]
    · simp
    · intro n hn
      by_cases hn0 : n ≤ 0
      · rw [hct n hn0]
        simp
      · rw [hch (-n) (by omega)]
        simp
  rw [hdg, hr2] at hr1
  have hm1 : (φ h).coeff (-1) = 0 := (mul_eq_zero.1 hr1).resolve_left hct1
  apply (hreg h).2
  intro n hn
  by_cases hn1 : n = -1
  · rw [hn1]
    exact hm1
  · exact hch n (by omega)

theorem MPertReg_formIn0 (hres : ∀ V : HPlace k F, ∃ r : KaehlerDifferential k F →ₗ[k] k,
    IsResidueMapAt V r) (B : HDiv k F) (hB0 : 0 ≤ B) (hB1 : ∀ V, B V ≤ 1) (g : F)
    (hg : FormIn B (dd (k := k) g)) : FormIn 0 (dd (k := k) g) := by
  intro V t ht
  obtain ⟨h, hdg, hh⟩ := hg V t ht
  refine ⟨h, hdg, ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
  have h0 : 0 ≤ B V := hB0 V
  have h1 := hB1 V
  rcases (show B V = 0 ∨ B V = 1 by omega) with hv | hv
  · rw [hv, neg_zero, zpow_zero] at hh
    exact hh
  · rw [hv] at hh
    obtain ⟨r, hr⟩ := hres V
    apply MPertReg_loc V r hr g t h ht hdg
    have ht0 : V.1.valuation t ≠ 0 := by
      intro h0'
      obtain ⟨t₀, φ, ⟨ht₀, hφt₀, _⟩, _⟩ := hr
      have := ht.2 t₀ ht₀.1
      rw [h0', le_zero_iff, Valuation.zero_iff] at this
      rw [this, map_zero] at hφt₀
      have hX : (LaurentSeriesX : LaurentSeries k) ≠ 0 := by simp [LaurentSeriesX]
      exact hX hφt₀.symm
    rw [map_mul]
    calc V.1.valuation t * V.1.valuation h ≤ V.1.valuation t * V.1.valuation t ^ (-(1 : ℤ)) := by
          gcongr
      _ = 1 := by rw [zpow_neg_one, mul_inv_cancel₀ ht0]

end G
end PadicSections
