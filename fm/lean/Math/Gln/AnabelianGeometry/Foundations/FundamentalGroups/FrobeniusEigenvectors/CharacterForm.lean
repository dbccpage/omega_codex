import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem castHom_eq_zero_of_mul_pow_eq_zero {l e : ℕ} (hl : 0 < l) (x : ZMod (l ^ (e + 1)))
    (hx : x * ((l ^ e : ℕ) : ZMod (l ^ (e + 1))) = 0) :
    ZMod.castHom (dvd_pow_self l (Nat.succ_ne_zero e)) (ZMod l) x = 0 := by
  have : NeZero (l ^ (e + 1)) := ⟨pow_ne_zero _ hl.ne'⟩
  have h1 : ((x.val * l ^ e : ℕ) : ZMod (l ^ (e + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hx
  have h2 : l ^ (e + 1) ∣ x.val * l ^ e := (ZMod.natCast_eq_zero_iff _ _).1 h1
  have h2' : l ^ e * l ∣ l ^ e * x.val := by
    rw [← pow_succ, mul_comm (l ^ e) x.val]; exact h2
  have h3 : l ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl e) h2'
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h3

theorem character_eigen_of_coker_bound_of_lift (hC : CharacterEigenvalueCokernelBounded) (hL : ContinuousCharacterLiftsPrimePower) : TwEigC := by
  intro k L A _ _ _ _ _ l S hT Q ph hph ga s hs σ hσ H hH hs1 hs2 h hh χ
  obtain ⟨e, he⟩ := hC k L A l S σ ⟨hT, Q, ph, hph, ga, s, hs, hσ⟩ H hH hs1 hs2
  obtain ⟨ch, hch, hχ⟩ := hL k L A l S hT H hH e χ
  obtain ⟨ch', -, hch'⟩ := he (e + 1) ch hch
  have hl : 0 < l := hT.2.2.2.2.2.1.pos
  have hfix : (⟨σ h.1, hs1 h.2⟩ : H) = h := Subtype.ext hh
  have h1 := hch' h
  rw [hfix, div_self'] at h1
  rw [hχ h]
  have h2 : Multiplicative.toAdd (ch h) * ((l ^ e : ℕ) : ZMod (l ^ (e + 1))) = 0 := by
    have := congrArg Multiplicative.toAdd h1
    rw [toAdd_pow, toAdd_one] at this
    rw [mul_comm, ← nsmul_eq_mul]; exact this
  rw [castHom_eq_zero_of_mul_pow_eq_zero hl _ h2]
  rfl

end G
end PadicSections

end
