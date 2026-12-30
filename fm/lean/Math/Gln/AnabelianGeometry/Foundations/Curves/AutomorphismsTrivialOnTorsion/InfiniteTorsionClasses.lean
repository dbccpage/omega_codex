import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismsTrivialOnTorsion.Reduction

noncomputable section

namespace PadicSections.G

open B

theorem infinite_primePow_torsion_picZero {K F : Type} [Field K] [Field F] [Algebra K F] {l : ℕ} (hl : l.Prime)
    (hP : PicHyp K F) {m : ℕ} (hm : 1 ≤ m) (hc : Nat.card (Pic0Tors K F l) = l ^ m) :
    {y : PicardZero K F | ∃ n : ℕ, (l ^ n) • y = 0}.Infinite := by
  have hfin : Finite (Pic0Tors K F l) := hP.fin l hl.one_lt.le
  have h1 : 1 < Nat.card (Pic0Tors K F l) := by
    rw [hc]; exact Nat.one_lt_pow (by omega) hl.one_lt
  have : Nontrivial (Pic0Tors K F l) := Finite.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨x, hx⟩ := exists_ne (0 : Pic0Tors K F l)
  have hx0 : (x : PicardZero K F) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxl : l • (x : PicardZero K F) = 0 := x.2
  have hy : ∀ j : ℕ, ∃ y : PicardZero K F, (l ^ j) • y = x := fun j =>
    hP.div (l ^ j) (Nat.one_le_pow _ _ hl.pos) x
  choose y hyj using hy
  have hz : ∀ k : ℕ, 1 ≤ k → (l ^ k) • (x : PicardZero K F) = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, mul_comm, mul_nsmul, hxl, nsmul_zero]
  apply Set.infinite_of_injective_forall_mem (f := y)
  · intro i j hij
    by_contra hne
    have key : ∀ a b : ℕ, a < b → y a = y b → False := by
      intro a b hab he
      have e1 := hyj b
      rw [← he, show b = (b - a) + a by omega, pow_add, mul_comm (l ^ (b - a)), mul_nsmul, hyj a,
        hz _ (by omega)] at e1
      exact hx0 e1.symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro j
    refine ⟨j + 1, ?_⟩
    rw [pow_succ, mul_nsmul, hyj j, hxl]

def picZeroRepresentative {K F : Type} [Field K] [Field F] [Algebra K F] (y : PicardZero K F) : HDiv K F :=
  (Quotient.out y : DegreeZeroDivisors K F).1

theorem picZeroRepresentative_deg {K F : Type} [Field K] [Field F] [Algebra K F] (y : PicardZero K F) :
    HDiv.deg (picZeroRepresentative y) = 0 :=
  (Quotient.out y : DegreeZeroDivisors K F).2

theorem picZeroRepresentative_tors {K F : Type} [Field K] [Field F] [Algebra K F] {y : PicardZero K F}
    {N : ℕ} (hy : N • y = 0) : N • picZeroRepresentative y ∈ Prin K F := by
  have e : y = QuotientAddGroup.mk (Quotient.out y : DegreeZeroDivisors K F) := (Quotient.out_eq y).symm
  rw [e, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  exact (AddSubgroup.mem_addSubgroupOf).1 hy

theorem picZeroRepresentative_inj {K F : Type} [Field K] [Field F] [Algebra K F] {y y' : PicardZero K F}
    (h : picZeroRepresentative y - picZeroRepresentative y' ∈ Prin K F) : y = y' := by
  rw [← Quotient.out_eq y, ← Quotient.out_eq y']
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := (Prin K F).neg_mem h
  simpa [picZeroRepresentative, sub_eq_add_neg, add_comm] using this

end PadicSections.G
