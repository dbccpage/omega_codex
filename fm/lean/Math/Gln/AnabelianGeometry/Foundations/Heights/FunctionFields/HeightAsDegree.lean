import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.OrderInExtension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
namespace HeightTranscendentalAlgebraic

open B Sa

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem od (hF : IsFunField k F) {x : F} (hx : x ≠ 0) {D : HDiv k F} (hD : IsDivOf k F x D)
    (V : HPlace k F) : placeOrder₅ k V x = D V := by
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hF
  rw [PlaceOrderUnderExtension.order_at_place_eq_ord hU hDv hx V, PadicSections.V.placeOrder_eq_of_isDivOf hU hD V]

theorem ht_tr (hF : IsFunField k F) {x : F} (hx : Transcendental k x) :
    ht k x = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ) := by
  classical
  obtain ⟨⟨D, hD⟩, h2⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hF x hx
  rw [(h2 D hD).2]
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  unfold ht HDiv.deg
  simp_rw [od hF hx0 hD]
  rw [Finsupp.sum]
  simp only [hdeg, Nat.cast_one, mul_one]
  rw [finsum_eq_sum_of_support_subset _ (s := (O.DivisorPolePart₂ D).support)]
  · rfl
  · intro V hV
    simp only [Function.mem_support] at hV
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, O.DivisorPolePart₂, Finsupp.mapRange_apply]
    exact hV

theorem ht_alg (hF : IsFunField k F) {x : F} (hx : IsAlgebraic k x) : ht k x = 0 := by
  classical
  obtain ⟨c, rfl⟩ := hF.2.2 x hx
  by_cases hc : c = 0
  · subst hc
    simp [ht, placeOrder₅]
  have hc0 : algebraMap k F c ≠ 0 := (map_ne_zero _).2 hc
  have hD : IsDivOf k F (algebraMap k F c) 0 := by
    intro V t _
    rw [PadicSections.V.CPDeg1_vconst V hc]
    simp
  unfold ht
  simp_rw [od hF hc0 hD]
  simp

end HeightTranscendentalAlgebraic
end G
end PadicSections
