import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G
namespace PlaceResidueConstants

open PadicSections.B PadicSections.O Polynomial

section
variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem res_uniq (V : HPlace K Y) {x : Y} {a a' : K}
    (h : V.1.valuation (x - algebraMap K Y a) < 1) (h' : V.1.valuation (x - algebraMap K Y a') < 1) :
    a = a' := by
  by_contra hne
  have h3 : V.1.valuation (algebraMap K Y (a' - a)) < 1 := by
    have e : algebraMap K Y (a' - a) = (x - algebraMap K Y a) - (x - algebraMap K Y a') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [PadicSections.V.CPDeg1_vconst V (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

open Classical in
def res (V : HPlace K Y) (x : Y) : K :=
  if h : ∃ a : K, V.1.valuation (x - algebraMap K Y a) < 1 then Classical.choose h else 0

theorem res_eq (V : HPlace K Y) {x : Y} {a : K} (h : V.1.valuation (x - algebraMap K Y a) < 1) :
    res V x = a := by
  have he : ∃ a : K, V.1.valuation (x - algebraMap K Y a) < 1 := ⟨a, h⟩
  unfold res
  rw [dif_pos he]
  exact res_uniq V (Classical.choose_spec he) h

theorem push_lt (T : ConstantPreservingAut₃ K Y) (V : HPlace K Y) (w : Y) :
    (HPlace.push T V).1.valuation (T.σ w) < 1 ↔ V.1.valuation w < 1 := by
  have := HPlace.push_lt_iff T V (T.σ w) 1
  simpa using this

theorem push_le (T : ConstantPreservingAut₃ K Y) (V : HPlace K Y) (w : Y) :
    (HPlace.push T V).1.valuation (T.σ w) ≤ 1 ↔ V.1.valuation w ≤ 1 := by
  have := HPlace.push_le_iff T V (T.σ w) 1
  simpa using this

theorem mem_of_lt (V : HPlace K Y) {x : Y} {a : K} (h : V.1.valuation (x - algebraMap K Y a) < 1) :
    x ∈ V.1 := by
  have e : x = (x - algebraMap K Y a) + algebraMap K Y a := by ring
  rw [e]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h.le) (V.2.1 a)

theorem place_valuation_algebraMap_mul (V : HPlace K Y) {c : K} (hc : c ≠ 0) (x : Y) :
    V.1.valuation (algebraMap K Y c * x) = V.1.valuation x := by
  rw [map_mul, PadicSections.V.CPDeg1_vconst V hc, one_mul]

end

end PlaceResidueConstants
end G
end PadicSections
