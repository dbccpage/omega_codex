import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem vconst_le (V : PadicSections.B.HPlace K F) (c : K) :
    V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem place_valuation_const (V : PadicSections.B.HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  apply le_antisymm (vconst_le V c)
  have h1 := vconst_le V c⁻¹
  have h2 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hlt
  push Not at hlt
  have : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h1
  rw [h2] at this
  exact lt_irrefl _ this

theorem const_eq_of_valuation_sub_lt_one₉ (V : PadicSections.B.HPlace K F) {z : F} {a a' : K}
    (h1 : V.1.valuation (z - algebraMap K F a) < 1) (h2 : V.1.valuation (z - algebraMap K F a') < 1) :
    a = a' := by
  by_contra hne
  have hc : a' - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have e : algebraMap K F (a' - a) = (z - algebraMap K F a) - (z - algebraMap K F a') := by
    rw [map_sub]; ring
  have := place_valuation_const V hc
  rw [e] at this
  have h3 := V.1.valuation.map_sub (z - algebraMap K F a) (z - algebraMap K F a')
  rw [this] at h3
  exact absurd (lt_of_le_of_lt h3 (max_lt h1 h2)) (lt_irrefl _)

theorem v_one_of_lt (V : PadicSections.B.HPlace K F) {z : F} {a c : K}
    (h1 : V.1.valuation (z - algebraMap K F a) < 1) (hne : a ≠ c) :
    V.1.valuation (z - algebraMap K F c) = 1 := by
  have e : z - algebraMap K F c = (z - algebraMap K F a) + algebraMap K F (a - c) := by
    rw [map_sub]; ring
  have hc : V.1.valuation (algebraMap K F (a - c)) = 1 := place_valuation_const V (sub_ne_zero.2 hne)
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact h1), hc]

theorem mem_place_of_valuation_sub_const_lt_one₂ (V : PadicSections.B.HPlace K F) {z : F} {a : K}
    (h1 : V.1.valuation (z - algebraMap K F a) < 1) : z ∈ V.1 := by
  have : z = (z - algebraMap K F a) + algebraMap K F a := by ring
  rw [this]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h1.le) (V.2.1 a)

theorem valuation_pos_of_uniformizer (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) :
    0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Ne.symm (PadicSections.B.Voc_unif_ne_zero V ht))

theorem valuation_eq_of_uniformizers₂ (V : PadicSections.B.HPlace K F) {t t' : F} (ht : PadicSections.B.IsUnif V t)
    (ht' : PadicSections.B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem unif_of_val (V : PadicSections.B.HPlace K F) {t t' : F} (ht : PadicSections.B.IsUnif V t)
    (he : V.1.valuation t' = V.1.valuation t) : PadicSections.B.IsUnif V t' :=
  ⟨he ▸ ht.1, fun a ha => he ▸ ht.2 a ha⟩

theorem divisor_apply_eq_of_valuation_eq_zpow (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {h : F} {D : PadicSections.B.HDiv K F}
    (hD : PadicSections.B.IsDivOf K F h D) {n : ℤ} (hv : V.1.valuation h = V.1.valuation t ^ n) : D V = n := by
  have e := hD V t ht
  rw [hv] at e
  exact ((zpow_right_inj₀ (valuation_pos_of_uniformizer V ht) (ne_of_lt ht.1)).1 e).symm

theorem divisor_apply_nonneg_of_valuation_le_one (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {h : F}
    {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D) (hv : V.1.valuation h ≤ 1) : 0 ≤ D V := by
  have e := hD V t ht
  rw [e] at hv
  by_contra hn
  push Not at hn
  have := (one_lt_zpow_iff_right_of_lt_one₀ (valuation_pos_of_uniformizer V ht) ht.1).2 hn
  exact absurd (lt_of_lt_of_le this hv) (lt_irrefl _)

theorem divisor_apply_pos_of_valuation_lt_one (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {h : F}
    {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D) (hv : V.1.valuation h < 1) : 0 < D V := by
  have e := hD V t ht
  rw [e] at hv
  exact (zpow_lt_one_iff_right_of_lt_one₀ (valuation_pos_of_uniformizer V ht) ht.1).1 hv

theorem lt_of_ord_pos (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {h : F}
    {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D) (hp : 0 < D V) : V.1.valuation h < 1 := by
  rw [hD V t ht]
  exact (zpow_lt_one_iff_right_of_lt_one₀ (valuation_pos_of_uniformizer V ht) ht.1).2 hp

theorem isDivOf_mul₁₄ {h h' : F} {D D' : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D)
    (hD' : PadicSections.B.IsDivOf K F h' D') : PadicSections.B.IsDivOf K F (h * h') (D + D') := fun V t ht => by
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ (PadicSections.B.Voc_unif_ne_zero V ht)]

theorem isDivOf_pow₁₂ {h : F} {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D) (n : ℕ) :
    PadicSections.B.IsDivOf K F (h ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hD V t ht, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]

theorem ne_zero_of_isDivOf₅ {h : F} {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D)
    (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) : h ≠ 0 := by
  intro h0
  have := hD V t ht
  rw [h0, map_zero] at this
  exact (zpow_ne_zero _ (PadicSections.B.Voc_unif_ne_zero V ht)) this.symm

end

end K
end PadicSections

end
