import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance instNeZeroPrimePowExactness (m : ℕ) : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def zmodPowSuccReduction (m : ℕ) : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) _

def zmodMulPowInclusion (m : ℕ) : ZMod p →+ ZMod (p ^ (m + 1)) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft ((p ^ m : ℕ) : ZMod (p ^ (m + 1)))).comp (Int.castAddHom _), by
    show ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * ((p : ℤ) : ZMod (p ^ (m + 1))) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self]⟩

def zmodValDivPow (m : ℕ) (x : ZMod (p ^ (m + 1))) : ZMod p := ((x.val / p ^ m : ℕ) : ZMod p)

def zmodPowSuccLift (m : ℕ) (x : ZMod (p ^ m)) : ZMod (p ^ (m + 1)) := (x.val : ZMod (p ^ (m + 1)))

theorem zmodInclusion_natCast (m q : ℕ) : zmodMulPowInclusion p m (q : ZMod p) = ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1))) := by
  have e : ((q : ℕ) : ZMod p) = ((q : ℤ) : ZMod p) := (Int.cast_natCast q).symm
  rw [e, zmodMulPowInclusion, ZMod.lift_coe]
  simp

theorem zmodPowSuccReduction_zmodPowSuccLift (m : ℕ) (x : ZMod (p ^ m)) : zmodPowSuccReduction p m (zmodPowSuccLift p m x) = x := by
  rw [zmodPowSuccLift, zmodPowSuccReduction, map_natCast, ZMod.natCast_zmod_val]

theorem zmodInclusion_dv_of_pi_eq_zero (m : ℕ) (x : ZMod (p ^ (m + 1))) (h : zmodPowSuccReduction p m x = 0) : zmodMulPowInclusion p m (zmodValDivPow p m x) = x := by
  have hx : ((x.val : ℕ) : ZMod (p ^ (m + 1))) = x := ZMod.natCast_zmod_val x
  rw [← hx, zmodPowSuccReduction, map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [zmodValDivPow, zmodInclusion_natCast, Nat.mul_div_cancel' h, hx]

theorem eq_zero_of_zmodInclusion_eq_zero (m : ℕ) (y : ZMod p) (h : zmodMulPowInclusion p m y = 0) : y = 0 := by
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  rw [← hy, zmodInclusion_natCast, ZMod.natCast_eq_zero_iff, pow_succ] at h
  have h2 : p ∣ y.val := Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos m) h
  rw [← hy, ZMod.natCast_eq_zero_iff]
  exact h2

theorem pi_zmodInclusion_eq_zero (m : ℕ) (y : ZMod p) : zmodPowSuccReduction p m (zmodMulPowInclusion p m y) = 0 := by
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  rw [← hy, zmodInclusion_natCast, zmodPowSuccReduction, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Dvd.intro _ rfl
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.EdgeClassDual
