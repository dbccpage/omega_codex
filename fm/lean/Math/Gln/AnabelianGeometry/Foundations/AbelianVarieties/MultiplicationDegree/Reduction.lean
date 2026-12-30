import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Defs

noncomputable section

open Classical

namespace PadicSections.G.DegreeFromParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree

theorem degree_or_digit_sums_of_parts (hQ : DgQ) (hG : DegreeGenericPoint) (hE : DegreeEquality) (hF : DegreeFiniteness) (hC : DegreeCount) : MultiplicationDegreeProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X hX
  obtain ⟨q1, q2, q3⟩ := hQ p K k Ω hp hU h T hT X
  have q1' := (hQ p K k Ω hp hU h T hT (p • X)).1
  have hXp := hG p K k Ω hp hU h T hT X hX
  have e1 := IntermediateField.relfinrank_mul_relfinrank q2 q1
  have e2 := IntermediateField.relfinrank_mul_relfinrank q1' q3
  have hb := hE p K k Ω hp hU h T hT X (p • X) hX hXp
  have hR := hF p K k Ω hp hU h T hT X hX
  have hc := hC p K k Ω hp hU h T hT X hX
  have hb0 : IntermediateField.relfinrank (SectionRatioField K k Ω T X) (PointFieldOverBase K k Ω T X) ≠ 0 := by
    intro h0; rw [← e1, h0, mul_zero] at hR; exact hR rfl
  rw [hb] at e1 hb0
  have : IntermediateField.relfinrank (SectionRatioField K k Ω T (p • X)) (SectionRatioField K k Ω T X) =
      IntermediateField.relfinrank (PointFieldOverBase K k Ω T (p • X)) (PointFieldOverBase K k Ω T X) := by
    have := e1.trans e2.symm
    rw [mul_comm (IntermediateField.relfinrank (SectionRatioField K k Ω T (p • X)) _)] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb0) this
  rw [this] at hc
  exact hc

end PadicSections.G.DegreeFromParts
