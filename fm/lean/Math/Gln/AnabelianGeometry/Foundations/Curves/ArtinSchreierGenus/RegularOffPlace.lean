import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.IntegralDenominator
noncomputable section
open Classical
namespace PadicSections.G.ValuationTransferRegular
open PadicSections.B

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]

theorem val_const (V : HPlace k F) {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.1.valuation (algebraMap k F c) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc))
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem val_transfer (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    {p : ℕ} {t : F} (ht : IsUnif V t) {t' : L}
    (hram : W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ p) {a : F} {r : ℤ}
    (ha : V.1.valuation a = V.1.valuation t ^ r) :
    W.1.valuation (algebraMap F L a) = W.1.valuation t' ^ ((p : ℤ) * r) := by
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h1 : V.1.valuation (a * t ^ (-r)) = 1 := by
    rw [map_mul, map_zpow₀, ha, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero]
  have h2 := (PadicSections.G.IntegralClosureFractions.cmp_eq V.1 W.1 hW _).2 h1
  have htE : W.1.valuation (algebraMap F L t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]; intro h; exact ht0 (by rw [h, map_zero])
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀] at h2
  have h3 : W.1.valuation (algebraMap F L a) = W.1.valuation (algebraMap F L t) ^ r := by
    rw [zpow_neg] at h2
    exact (mul_inv_eq_one₀ (zpow_ne_zero _ htE)).1 h2
  rw [h3, hram, ← zpow_natCast, ← zpow_mul]

theorem reg_off (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    (hext : ∀ Q : HPlace k F, ∃ Q' : HPlace k L, Q'.1.comap (algebraMap F L) = Q.1) {a : F}
    (ha : ∀ Q' : HPlace k L, Q' ≠ W → algebraMap F L a ∈ Q'.1) : ∀ Q : HPlace k F, Q ≠ V → a ∈ Q.1 := by
  intro Q hQ
  obtain ⟨Q', hQ'⟩ := hext Q
  have hne : Q' ≠ W := by
    rintro rfl; exact hQ (Subtype.ext (hQ'.symm.trans hW))
  have := ha Q' hne
  rw [← hQ']; exact this

theorem ord_nonpos (V : HPlace k F) (hconst : ∀ a : F, (∀ Q : HPlace k F, a ∈ Q.1) → ∃ c : k, algebraMap k F c = a)
    {t : F} (ht : IsUnif V t) {a : F} (ha0 : a ≠ 0) (hreg : ∀ Q : HPlace k F, Q ≠ V → a ∈ Q.1) {r : ℤ}
    (ha : V.1.valuation a = V.1.valuation t ^ r) : r ≤ 0 := by
  by_contra hr
  push Not at hr
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 ht0) ht.1
  have hlt : V.1.valuation a < 1 := by rw [ha, ← zpow_zero (V.1.valuation t)]; exact hanti hr
  have hV : a ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hlt.le
  obtain ⟨c, hc⟩ := hconst a (fun Q => if h : Q = V then h ▸ hV else hreg Q h)
  have hc0 : c ≠ 0 := by rintro rfl; exact ha0 (by rw [← hc, map_zero])
  rw [← hc, val_const V hc0] at hlt
  exact lt_irrefl _ hlt

end PadicSections.G.ValuationTransferRegular
