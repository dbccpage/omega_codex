import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AdicLimitOfResidues

variable (l : ℕ) [Fact l.Prime]

def cSeq : Subring (∀ n : ℕ, ZMod (l ^ n)) where
  carrier := {x | ∀ k1 k2 (h : k1 ≤ k2),
    ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ k1)) (x k2) = x k1}
  mul_mem' := by
    intro a b ha hb k1 k2 h
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul] at *
    rw [ha k1 k2 h, hb k1 k2 h]
  one_mem' := by intro k1 k2 h; simp only [Pi.one_apply, map_one]
  add_mem' := by
    intro a b ha hb k1 k2 h
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add] at *
    rw [ha k1 k2 h, hb k1 k2 h]
  zero_mem' := by intro k1 k2 h; simp only [Pi.zero_apply, map_zero]
  neg_mem' := by
    intro a ha k1 k2 h
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, map_neg] at *
    rw [ha k1 k2 h]

def residueSeqEval (n : ℕ) : cSeq l →+* ZMod (l ^ n) := (Pi.evalRingHom _ n).comp (cSeq l).subtype

lemma castHom_comp_residueSeqEval : ∀ (k1 k2) (hk : k1 ≤ k2),
    (ZMod.castHom (pow_dvd_pow l hk) _).comp (residueSeqEval l k2) = residueSeqEval l k1 := by
  intro k1 k2 hk; ext x; exact x.2 k1 k2 hk

def cLim : cSeq l →+* ℤ_[l] := PadicInt.lift (castHom_comp_residueSeqEval l)

theorem toZModPow_cLim (n : ℕ) (x : cSeq l) : PadicInt.toZModPow n (cLim l x) = x.1 n := by
  have := PadicInt.lift_spec (castHom_comp_residueSeqEval l) n
  exact RingHom.congr_fun this x

def extendLevelZero (x : ∀ n : ℕ, ZMod (l ^ (n + 1))) : ∀ n : ℕ, ZMod (l ^ n)
  | 0 => 0
  | n + 1 => x n

lemma extendLevelZero_mem_compatibleSeq (x : ∀ n : ℕ, ZMod (l ^ (n + 1)))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow l (Nat.le_succ (n + 1))) (ZMod (l ^ (n + 1))) (x (n + 1)) = x n) :
    extendLevelZero l x ∈ cSeq l := by
  have step : ∀ k, ZMod.castHom (pow_dvd_pow l (Nat.le_succ k)) (ZMod (l ^ k)) (extendLevelZero l x (k + 1))
      = extendLevelZero l x k := by
    intro k
    cases k with
    | zero => exact Subsingleton.elim (α := ZMod 1) _ _
    | succ k => exact hx k
  intro k1 k2 h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero =>
    have : ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ k1)) = RingHom.id _ := Subsingleton.elim _ _
    rw [this]; rfl
  | succ j ih =>
    have e : ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ k1)) =
        (ZMod.castHom (pow_dvd_pow l (Nat.le_add_right k1 j)) (ZMod (l ^ k1))).comp
          (ZMod.castHom (pow_dvd_pow l (Nat.le_succ (k1 + j))) (ZMod (l ^ (k1 + j)))) :=
      Subsingleton.elim _ _
    rw [e, RingHom.comp_apply]
    exact (congrArg _ (step (k1 + j))).trans (ih (Nat.le_add_right k1 j))

def seqLim (x : ∀ n : ℕ, ZMod (l ^ (n + 1)))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow l (Nat.le_succ (n + 1))) (ZMod (l ^ (n + 1))) (x (n + 1)) = x n) :
    ℤ_[l] :=
  cLim l ⟨extendLevelZero l x, extendLevelZero_mem_compatibleSeq l x hx⟩

theorem toZModPow_seqLim (x : ∀ n : ℕ, ZMod (l ^ (n + 1)))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow l (Nat.le_succ (n + 1))) (ZMod (l ^ (n + 1))) (x (n + 1)) = x n)
    (n : ℕ) : PadicInt.toZModPow (n + 1) (seqLim l x hx) = x n :=
  toZModPow_cLim l (n + 1) _

theorem eq_of_toZModPow_succ {a b : ℤ_[l]}
    (h : ∀ n : ℕ, PadicInt.toZModPow (n + 1) a = PadicInt.toZModPow (n + 1) b) : a = b := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  cases n with
  | zero => exact Subsingleton.elim (α := ZMod 1) _ _
  | succ n => exact h n

end AdicLimitOfResidues
end G
end PadicSections
