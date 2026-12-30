import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G

open PadicSections.B

def genRigOneF3Cnt_mul {K F : Type} [Field K] [Field F] [Algebra K F] (l c : ℕ) :
    Pic0Tors K F (l ^ (c + 1)) →+ Pic0Tors K F (l ^ c) :=
  ((nsmulAddMonoidHom l : PicardZero K F →+ PicardZero K F).comp (Pic0Tors K F (l ^ (c + 1))).subtype).codRestrict
    (Pic0Tors K F (l ^ c)) fun x => by
      change l ^ c • l • (x : PicardZero K F) = 0
      rw [smul_smul, ← pow_succ]; exact x.2

theorem genRigOneF3Cnt_mul_val {K F : Type} [Field K] [Field F] [Algebra K F] (l c : ℕ)
    (x : Pic0Tors K F (l ^ (c + 1))) :
    ((genRigOneF3Cnt_mul l c x : Pic0Tors K F (l ^ c)) : PicardZero K F) = l • (x : PicardZero K F) := rfl

theorem genRigOneF3Cnt_surj {K F : Type} [Field K] [Field F] [Algebra K F] (l c : ℕ)
    (hdiv : ∀ x : PicardZero K F, ∃ y : PicardZero K F, l • y = x) :
    Function.Surjective (genRigOneF3Cnt_mul (K := K) (F := F) l c) := by
  intro y
  obtain ⟨z, hz⟩ := hdiv (y : PicardZero K F)
  have hz' : z ∈ Pic0Tors K F (l ^ (c + 1)) := by
    change l ^ (c + 1) • z = 0
    rw [pow_succ, ← smul_smul, hz]; exact y.2
  exact ⟨⟨z, hz'⟩, Subtype.ext ((genRigOneF3Cnt_mul_val l c _).trans hz)⟩

theorem genRigOneF3Cnt_ker {K F : Type} [Field K] [Field F] [Algebra K F] (l c : ℕ) :
    Nat.card (genRigOneF3Cnt_mul (K := K) (F := F) l c).ker = Nat.card (Pic0Tors K F l) := by
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨((x : Pic0Tors K F (l ^ (c + 1))) : PicardZero K F), ?_⟩
      invFun := fun y => ⟨⟨(y : PicardZero K F), ?_⟩, ?_⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext rfl }
  · have h := congrArg Subtype.val ((AddMonoidHom.mem_ker).1 x.2)
    rw [genRigOneF3Cnt_mul_val] at h
    exact h
  · change l ^ (c + 1) • (y : PicardZero K F) = 0
    rw [pow_succ, ← smul_smul]
    have : l • (y : PicardZero K F) = 0 := y.2
    rw [this, smul_zero]
  · rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    rw [genRigOneF3Cnt_mul_val]
    exact y.2

theorem genRigOneF3Cnt_step {K F : Type} [Field K] [Field F] [Algebra K F] (l c : ℕ)
    (hdiv : ∀ x : PicardZero K F, ∃ y : PicardZero K F, l • y = x) :
    Nat.card (Pic0Tors K F (l ^ (c + 1))) =
      Nat.card (Pic0Tors K F l) * Nat.card (Pic0Tors K F (l ^ c)) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (genRigOneF3Cnt_mul (K := K) (F := F) l c).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
      (genRigOneF3Cnt_surj l c hdiv)).toEquiv,
    genRigOneF3Cnt_ker, mul_comm]

theorem genRigOneF3Cnt_pow {K F : Type} [Field K] [Field F] [Algebra K F] (l n : ℕ)
    (hdiv : ∀ x : PicardZero K F, ∃ y : PicardZero K F, l • y = x)
    (hl : Nat.card (Pic0Tors K F l) = l ^ n) (c : ℕ) :
    Nat.card (Pic0Tors K F (l ^ c)) = (l ^ c) ^ n := by
  induction c with
  | zero =>
    simp only [pow_zero, one_pow]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨0⟩⟩
    have ha : (1 : ℕ) • (a : PicardZero K F) = 0 := a.2
    have hb : (1 : ℕ) • (b : PicardZero K F) = 0 := b.2
    rw [one_smul] at ha hb; rw [ha, hb]
  | succ c ih =>
    rw [genRigOneF3Cnt_step l c hdiv, hl, ih, ← mul_pow, ← pow_succ']

end PadicSections.G
