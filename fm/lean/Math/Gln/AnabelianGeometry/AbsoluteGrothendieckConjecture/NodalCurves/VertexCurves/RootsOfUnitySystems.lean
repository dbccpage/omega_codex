import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.PowerSeriesQuotients

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rootsOfUnitySystem_add_pow {k : Type} [Field k] {ε : ℕ → k} (h : CurveSurfaceGroup.Eps p ε) (e d : ℕ) :
    ε (e + d) ^ (p ^ d) = ε e := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_mul, show e + (d + 1) = (e + d) + 1 by omega, (h (e + d)).2, ih]

theorem exists_unit_rootsOfUnitySystem_eq_pow {k : Type} [Field k] {ε ε0 : ℕ → k} (h : CurveSurfaceGroup.Eps p ε) (h0 : CurveSurfaceGroup.Eps p ε0) :
    ∃ b : ℤ_[p]ˣ, ∀ e : ℕ, ε e = ε0 e ^ (PadicInt.toZModPow e (b : ℤ_[p])).val := by
  have hp : p.Prime := Fact.out
  have hi : ∀ e, ∃ i < p ^ e, ε0 e ^ i = ε e := fun e =>
    (h0 e).1.eq_pow_of_pow_eq_one (h e).1.pow_eq_one
  choose i hi1 hi2 using hi
  have hval : ∀ e, ((i e : ZMod (p ^ e))).val = i e := fun e => ZMod.val_cast_of_lt (hi1 e)
  have hcomp : ∀ e e' (hee : e ≤ e'), ZMod.castHom (pow_dvd_pow p hee) (ZMod (p ^ e)) (i e' : ZMod (p ^ e')) =
      (i e : ZMod (p ^ e)) := by
    intro e e' hee
    rw [map_natCast]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hee
    have e1 : ε0 e ^ (i (e + d)) = ε0 e ^ (i e) := by
      rw [hi2 e, ← rootsOfUnitySystem_add_pow h0 e d, ← pow_mul, mul_comm, pow_mul, hi2, rootsOfUnitySystem_add_pow h e d]
    have e2 : ε0 e ^ (i (e + d) % p ^ e) = ε0 e ^ (i e) := by
      rw [← e1]
      conv_rhs => rw [← Nat.mod_add_div (i (e + d)) (p ^ e)]
      rw [pow_add, pow_mul, (h0 e).1.pow_eq_one, one_pow, mul_one]
    have e3 := (h0 e).1.pow_inj (Nat.mod_lt _ (pow_pos hp.pos e)) (hi1 e) e2
    rw [← ZMod.natCast_mod (i (e + d)) (p ^ e), e3]
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.exists_padicInt_of_compatible p (fun e => (i e : ZMod (p ^ e))) hcomp
  have hu : IsUnit c := by
    rw [PadicInt.isUnit_iff]
    by_contra hne
    have hlt : ‖c‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one c) hne
    obtain ⟨d, hd⟩ := (PadicInt.norm_lt_one_iff_dvd c).1 hlt
    have h1 : PadicInt.toZModPow 1 c = 0 := by
      have hp0 : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by
        rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd, pow_one]
      rw [hd, map_mul, map_natCast, hp0, zero_mul]
    have h2 := hc 1
    rw [h1] at h2
    have h3 : i 1 = 0 := by
      have := congrArg ZMod.val h2
      rw [hval 1, ZMod.val_zero] at this
      exact this.symm
    have h4 := hi2 1
    rw [h3, pow_zero] at h4
    exact (h 1).1.ne_one (by rw [pow_one]; exact hp.one_lt) h4.symm
  refine ⟨hu.unit, fun e => ?_⟩
  rw [IsUnit.unit_spec, hc e, hval e]
  exact (hi2 e).symm

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
