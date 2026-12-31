import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section V
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem val_iff_valuation_sub_lt_one {V : HPlace k L} {f : L} {c : k} :
    Val V f c ↔ V.1.valuation (f - algebraMap k L c) < 1 := Iff.rfl

theorem val_add_val {V : HPlace k L} {f g : L} {c d : k} (hf : Val V f c) (hg : Val V g d) :
    Val V (f + g) (c + d) := by
  rw [val_iff_valuation_sub_lt_one] at *
  have e : f + g - algebraMap k L (c + d) = (f - algebraMap k L c) + (g - algebraMap k L d) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt hf hg)

theorem val_smul_const₂ {V : HPlace k L} {f : L} {c : k} (a : k) (hf : Val V f c) :
    Val V (a • f) (a * c) := by
  rw [val_iff_valuation_sub_lt_one] at *
  have e : a • f - algebraMap k L (a * c) = algebraMap k L a * (f - algebraMap k L c) := by
    rw [Algebra.smul_def, map_mul]; ring
  rw [e, map_mul]
  have ha : V.1.valuation (algebraMap k L a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hf

theorem val_zero_zero (V : HPlace k L) : Val V 0 0 := by
  rw [val_iff_valuation_sub_lt_one, map_zero, sub_zero, map_zero]; exact zero_lt_one

theorem valuation_algebraMap_const_eq_one₉ (V : HPlace k L) {e : k} (he : e ≠ 0) :
    V.1.valuation (algebraMap k L e) = 1 := by
  have h1 : algebraMap k L e ∈ V.1 := V.2.1 e
  have h2 : (algebraMap k L e)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have hne : algebraMap k L e ≠ 0 := (_root_.map_ne_zero _).2 he
  apply le_antisymm ((V.1.valuation_le_one_iff _).2 h1)
  have := (V.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at this
  have hv : V.1.valuation (algebraMap k L e) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  by_contra hlt
  push Not at hlt
  exact absurd this (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hv, hlt⟩))

theorem val_unique_value {V : HPlace k L} {f : L} {c c' : k} (h : Val V f c) (h' : Val V f c') :
    c = c' := by
  rw [val_iff_valuation_sub_lt_one] at h h'
  by_contra hne
  have e : algebraMap k L (c' - c) = (f - algebraMap k L c) - (f - algebraMap k L c') := by
    rw [map_sub]; ring
  have h3 : V.1.valuation (algebraMap k L (c' - c)) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h h')
  rw [valuation_algebraMap_const_eq_one₉ V (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

def ValueAtPlace₃ (V : HPlace k L) (f : L) : k := if h : ∃ c, Val V f c then h.choose else 0

theorem valueAtPlace_eq_of_val {V : HPlace k L} {f : L} {c : k} (h : Val V f c) : ValueAtPlace₃ V f = c := by
  have hex : ∃ c, Val V f c := ⟨c, h⟩
  unfold ValueAtPlace₃
  rw [dif_pos hex]
  exact val_unique_value hex.choose_spec h
end V
end PadicSections.G.LocalCurveModels
