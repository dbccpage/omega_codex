import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement

noncomputable section

namespace PadicSections
namespace G

open B

theorem zmod_castHom_eq_zero_of_pow_smul_eq_zero (l e : ℕ) (hl : 0 < l) (a : ZMod (l ^ (e + 1))) (h : (l ^ e) • a = 0) :
    ZMod.castHom (dvd_pow_self l (Nat.succ_ne_zero e)) (ZMod l) a = 0 := by
  have : NeZero (l ^ (e + 1)) := ⟨pow_ne_zero _ hl.ne'⟩
  have : NeZero l := ⟨hl.ne'⟩
  have h1 : ((l ^ e * a.val : ℕ) : ZMod (l ^ (e + 1))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h1' : l ^ e * l ∣ l ^ e * a.val := by rwa [← pow_succ]
  have h2 : l ∣ a.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl e) h1'
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact h2

theorem cusp_first_half_of_annihilated_of_lifting (hK : EigenelementCharAnnihilated) (hL : UnramifiedCharLifting₂) : FrobeniusEigenKilledByUnramified := by
  intro k L A _ _ _ _ _ l S hb hC Q ph hF H hHo hst x hx ch hcho hur
  obtain ⟨e, he⟩ := hK k L A l S hb hC Q ph hF H hHo hst
  obtain ⟨ch', ho', hu', hred⟩ := hL k L A l S hb hC H hHo e ch hcho hur
  have h1 := he x hx ch' ho' hu'
  apply Multiplicative.toAdd.injective
  rw [hred x, toAdd_one]
  apply zmod_castHom_eq_zero_of_pow_smul_eq_zero l e hb.2.2.2.2.1.pos
  rw [← toAdd_pow, h1, toAdd_one]

end G
end PadicSections

end
