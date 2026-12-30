import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegreeStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

theorem degreeEqPoleDivisorDegree_holds : DegreeEqPoleDivisorDegree := by
  intro k L _ _ _ _ hL f D hf hD
  have hdeg : ∀ V : HPlace k L, V.deg = 1 := (PadicSections.V.CBaseT_base k L hL).2.2.2.2.2.1
  obtain ⟨-, h⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k L hL f hf).2 D hD
  rw [h]
  unfold PadicSections.O.DivisorPolePart₂ HDiv.deg
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [hdeg V, Nat.cast_one, mul_one]

end G
end PadicSections
