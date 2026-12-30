import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Descent

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

def divisibleDivisorSubgroup (n : ℕ) : AddSubgroup (B.HDiv k L) where
  carrier := {D | ∃ y ∈ B.DegreeZeroDivisors k L, D - n • y ∈ B.Prin k L}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨y, hy, ha⟩ ⟨z, hz, hb⟩
    refine ⟨y + z, add_mem hy hz, ?_⟩
    have : a + b - n • (y + z) = (a - n • y) + (b - n • z) := by rw [smul_add]; abel
    rw [this]; exact add_mem ha hb
  neg_mem' := by
    rintro a ⟨y, hy, ha⟩
    refine ⟨-y, neg_mem hy, ?_⟩
    have : -a - n • (-y) = -(a - n • y) := by rw [smul_neg]; abel
    rw [this]; exact neg_mem ha

theorem degZeroDivisible_of_gen (hdeg : ∀ V : B.HPlace k L, V.deg = 1) (n : ℕ) (x0 : B.HPlace k L)
    (h : ∀ V : B.HPlace k L, Finsupp.single V (1 : ℤ) - Finsupp.single x0 (1 : ℤ) ∈ divisibleDivisorSubgroup (k := k) n) :
    degZeroDivisible n k L := by
  have key : ∀ D : B.HDiv k L, D - (D.sum fun _ m => m) • Finsupp.single x0 (1 : ℤ) ∈ divisibleDivisorSubgroup (k := k) n := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp only [Finsupp.sum_zero_index, zero_smul, sub_zero]; exact zero_mem _
    | add a b ha hb =>
      have e : (a + b) - ((a + b).sum fun _ m => m) • Finsupp.single x0 (1 : ℤ) =
          (a - (a.sum fun _ m => m) • Finsupp.single x0 (1 : ℤ)) +
            (b - (b.sum fun _ m => m) • Finsupp.single x0 (1 : ℤ)) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]; abel
      rw [e]; exact add_mem ha hb
    | single V m =>
      rw [Finsupp.sum_single_index rfl]
      have e : Finsupp.single V m - m • Finsupp.single x0 (1 : ℤ) =
          m • (Finsupp.single V (1 : ℤ) - Finsupp.single x0 (1 : ℤ)) := by
        rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]; exact zsmul_mem (h V) m
  intro D hD
  have hD0 : D.deg = 0 := hD
  rw [deg_eq_sum_of_forall_deg_eq_one hdeg] at hD0
  have := key D
  rw [hD0, zero_smul, sub_zero] at this
  exact this

theorem degZeroDivisible_of_shift (hdeg : ∀ V : B.HPlace k L, V.deg = 1) (n : ℕ) (x0 : B.HPlace k L) (c : B.HDiv k L)
    (h : ∀ V : B.HPlace k L, c + Finsupp.single V (1 : ℤ) ∈ divisibleDivisorSubgroup (k := k) n) : degZeroDivisible n k L := by
  apply degZeroDivisible_of_gen hdeg n x0
  intro V
  have e : Finsupp.single V (1 : ℤ) - Finsupp.single x0 (1 : ℤ) =
      (c + Finsupp.single V (1 : ℤ)) - (c + Finsupp.single x0 (1 : ℤ)) := by abel
  rw [e]; exact sub_mem (h V) (h x0)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
