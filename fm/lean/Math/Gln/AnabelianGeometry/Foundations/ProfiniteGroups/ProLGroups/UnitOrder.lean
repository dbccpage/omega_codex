import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

namespace PadicSections
namespace G

theorem cgUnitOrd_holds : PadicSections.G.UnitResidueNotKilledByPow := by
  intro l a hl x hx h
  have : NeZero (l ^ (a + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  apply hx
  have hx' : x = ((x.val : ℕ) : ZMod (l ^ (a + 1))) := (ZMod.natCast_zmod_val x).symm
  rw [hx'] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h2 : l ^ a * l ∣ l ^ a * x.val := by rw [← pow_succ]; exact h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos a) h2

end G
end PadicSections
