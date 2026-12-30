import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.CorrespondingPairs

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

def ValueRatioRel (be : HPlace k L ≃ HPlace k' L') (V W : HPlace k L) (a : k) (b : k') : Prop :=
  ∃ (h : L) (h' : L'), IsDivisorPartner be h h' ∧ h ∈ V.1 ∧ h ∈ W.1 ∧ PlaceValue W h ≠ 0 ∧
    PlaceValue V h = a * PlaceValue W h ∧ PlaceValue (be V) h' = b * PlaceValue (be W) h'

variable {be : HPlace k L ≃ HPlace k' L'}
variable [IsAlgClosed k] [IsAlgClosed k'] (hF : IsFunField k L) (hF' : IsFunField k' L')
include hF hF'

theorem ValueRatioRel.one (V W : HPlace k L) : ValueRatioRel be V W 1 1 :=
  ⟨1, 1, IsDivisorPartner.one, V.1.one_mem, W.1.one_mem, by rw [placeValue_one₃]; exact one_ne_zero,
    by rw [one_mul, placeValue_one₃, placeValue_one₃], by rw [one_mul, placeValue_one₃, placeValue_one₃]⟩

theorem ValueRatioRel.mul {V W : HPlace k L} {a c : k} {b d : k'} (h1 : ValueRatioRel be V W a b)
    (h2 : ValueRatioRel be V W c d) : ValueRatioRel be V W (a * c) (b * d) := by
  obtain ⟨f, f', p, mV, mW, e, ev, ev'⟩ := h1
  obtain ⟨g, g', q, nV, nW, e2, ew, ew'⟩ := h2
  have mV' := (p.mem_iff hF hF' V).1 mV
  have mW' := (p.mem_iff hF hF' W).1 mW
  have nV' := (q.mem_iff hF hF' V).1 nV
  have nW' := (q.mem_iff hF hF' W).1 nW
  refine ⟨f * g, f' * g', p.mul q, V.1.mul_mem _ _ mV nV, W.1.mul_mem _ _ mW nW, ?_, ?_, ?_⟩
  · rw [placeValue_mul₂ hF mW nW]; exact mul_ne_zero e e2
  · rw [placeValue_mul₂ hF mW nW, placeValue_mul₂ hF mV nV, ev, ew]; ring
  · rw [placeValue_mul₂ hF' mW' nW', placeValue_mul₂ hF' mV' nV', ev', ew']; ring

theorem ValueRatioRel.func (exists_place_above₆ : FibrePropertyAll be) {V W : HPlace k L} {a : k} {b₁ b₂ : k'}
    (h1 : ValueRatioRel be V W a b₁) (h2 : ValueRatioRel be V W a b₂) : b₁ = b₂ := by
  obtain ⟨f, f', p, mV, mW, e, ev, ev'⟩ := h1
  obtain ⟨g, g', q, nV, nW, e2, ew, ew'⟩ := h2
  have mV' := (p.mem_iff hF hF' V).1 mV
  have mW' := (p.mem_iff hF hF' W).1 mW
  have nV' := (q.mem_iff hF hF' V).1 nV
  have nW' := (q.mem_iff hF hF' W).1 nW
  have e' : PlaceValue (be W) f' ≠ 0 := fun h => e ((p.ev_zero_iff hF hF' mW).2 h)
  have e2' : PlaceValue (be W) g' ≠ 0 := fun h => e2 ((q.ev_zero_iff hF hF' nW).2 h)
  by_cases ha : a = 0
  · subst ha
    have z1 : PlaceValue (be V) f' = 0 := (p.ev_zero_iff hF hF' mV).1 (by rw [ev, zero_mul])
    have z2 : PlaceValue (be V) g' = 0 := (q.ev_zero_iff hF hF' nV).1 (by rw [ew, zero_mul])
    rw [z1] at ev'; rw [z2] at ew'
    rw [(mul_eq_zero.1 ev'.symm).resolve_right e', (mul_eq_zero.1 ew'.symm).resolve_right e2']
  · have hv2 : PlaceValue V g ≠ 0 := by rw [ew]; exact mul_ne_zero ha e2
    have hv2' : PlaceValue (be V) g' ≠ 0 := fun h => hv2 ((q.ev_zero_iff hF hF' nV).2 h)
    have hb2 : b₂ ≠ 0 := by
      rintro rfl; rw [zero_mul] at ew'; exact hv2' ew'
    have gV : f * g⁻¹ ∈ V.1 := V.1.mul_mem _ _ mV (inv_mem_of_placeValue_ne_zero hF nV hv2)
    have gW : f * g⁻¹ ∈ W.1 := W.1.mul_mem _ _ mW (inv_mem_of_placeValue_ne_zero hF nW e2)
    have eV : PlaceValue V (f * g⁻¹) = PlaceValue V f * (PlaceValue V g)⁻¹ := by
      rw [placeValue_mul₂ hF mV (inv_mem_of_placeValue_ne_zero hF nV hv2), placeValue_inv hF nV hv2]
    have eW : PlaceValue W (f * g⁻¹) = PlaceValue W f * (PlaceValue W g)⁻¹ := by
      rw [placeValue_mul₂ hF mW (inv_mem_of_placeValue_ne_zero hF nW e2), placeValue_inv hF nW e2]
    have heq : PlaceValue V (f * g⁻¹) = PlaceValue W (f * g⁻¹) := by
      rw [eV, eW, ev, ew]; field_simp
    have key := (p.mul q.inv).ev_eq hF hF' exists_place_above₆ gV gW heq
    rw [placeValue_mul₂ hF' mV' (inv_mem_of_placeValue_ne_zero hF' nV' hv2'), placeValue_inv hF' nV' hv2',
      placeValue_mul₂ hF' mW' (inv_mem_of_placeValue_ne_zero hF' nW' e2'), placeValue_inv hF' nW' e2', ev', ew'] at key
    field_simp at key
    exact key

end G
end PadicSections
