import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.SumZeroRealised
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.CuspOrbitSum

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
noncomputable section

theorem character_values_on_cusp_elements : Val_Cut := by
  intro F _ _ _ _ _ _ g n α β x U n1 cb tb m a hm hx hU hL
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  let _ : Fintype (F ⧸ U) := Fintype.ofFinite _
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · rintro ⟨l, hl, hv⟩
    rw [← sum_character_cuspElement_eq_zero hU hx.1 hL hl]
    exact Finset.sum_congr rfl fun b _ => (hv b).symm
  · intro ha
    exact exists_character_cusp_values_of_sum_eq_zero hx hU hL a ha

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
