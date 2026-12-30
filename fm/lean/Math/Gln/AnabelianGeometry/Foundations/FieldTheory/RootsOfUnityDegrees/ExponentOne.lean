import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.PrimePowerCancellation

namespace PadicSections
namespace G

theorem exponentOneAtPrimePowers_holds : ExponentOneAtPrimePowers := by
  intro l hl ab hab G' G _ _ _ _ D h01 th a hF h6 k
  obtain ⟨d0, hd0, ⟨g0, hg0⟩, -, -⟩ := h01.deg'_d0
  obtain ⟨e, u, hu, hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' l hl.one_lt.ne'
  obtain ⟨b, hb⟩ := hab (k + e)
  have hm : (D.deg' g0).1 (ab b) = a.1 (ab b) * (D.deg (th g0)).1 (ab b) := by
    rw [hF.2.1 g0]; rfl
  rw [h6 b g0, hg0] at hm
  change (d0 : ZMod (ab b)) = a.1 (ab b) * (d0 : ZMod (ab b)) at hm
  let P : ℕ+ := ⟨l ^ (k + e), pow_pos hl.pos _⟩
  have hc : ZMod.castHom hb (ZMod P) (a.1 (ab b)) = a.1 P := a.2 P (ab b) hb
  have hm2 : (show ZMod (l ^ (k + e)) from a.1 P) * ((l ^ e * u : ℕ) : ZMod (l ^ (k + e))) =
      ((l ^ e * u : ℕ) : ZMod (l ^ (k + e))) := by
    rw [← hdu]
    have h := congrArg (ZMod.castHom hb (ZMod P)) hm
    rw [map_mul, map_natCast, hc] at h
    exact h.symm
  have hfin := castHom_eq_one_of_mul_primePow_unit_eq l e k u hl hu (show ZMod (l ^ (k + e)) from a.1 P) hm2
  have hc2 := a.2 ⟨l ^ k, pow_pos hl.pos k⟩ P (pow_dvd_pow l (Nat.le_add_right k e))
  rw [← hc2]
  exact hfin

end G
end PadicSections
