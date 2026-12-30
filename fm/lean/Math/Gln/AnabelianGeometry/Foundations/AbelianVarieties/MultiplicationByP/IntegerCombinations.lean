import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.Mv

section
variable {M : Type} [AddCommGroup M] {r : ℕ} (C : Fin r → M)

def IntegerCombinationPoint (u : Fin r → ℤ) : M := ∑ j, u j • C j

theorem integerCombinationPoint_single (s : Fin r) : IntegerCombinationPoint C (Pi.single s 1) = C s := by
  unfold IntegerCombinationPoint
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; rw [Pi.single_apply, if_neg hb, zero_smul]
  · simp

theorem integerCombinationPoint_add (u v : Fin r → ℤ) :
    IntegerCombinationPoint C (u + v) = IntegerCombinationPoint C u + IntegerCombinationPoint C v := by
  unfold IntegerCombinationPoint; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem integerCombinationPoint_neg (u : Fin r → ℤ) : IntegerCombinationPoint C (-u) = -IntegerCombinationPoint C u := by
  unfold IntegerCombinationPoint; simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem integerCombinationPoint_sub (u v : Fin r → ℤ) :
    IntegerCombinationPoint C (u - v) = IntegerCombinationPoint C u - IntegerCombinationPoint C v := by
  rw [sub_eq_add_neg, integerCombinationPoint_add, integerCombinationPoint_neg, ← sub_eq_add_neg]

theorem integerCombinationPoint_smul (c : ℤ) (u : Fin r → ℤ) : IntegerCombinationPoint C (c • u) = c • IntegerCombinationPoint C u := by
  unfold IntegerCombinationPoint; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem integerCombinationPoint_sum {ι : Type} [Fintype ι] (u : ι → Fin r → ℤ) :
    IntegerCombinationPoint C (∑ i, u i) = ∑ i, IntegerCombinationPoint C (u i) := by
  unfold IntegerCombinationPoint
  simp only [Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

end

theorem intLinearCombination_cons_cons {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : PadicSections.G.ThetaVarieties.ThetaVarietyData K Ω) {r : ℕ}
    (C : Fin r → T.M) (X : T.M) (a : ℤ) (u : Fin r → ℤ) :
    T.intLinearCombination (Fin.cons a u : Fin (r + 1) → ℤ) (Fin.cons X C) = a • X + IntegerCombinationPoint C u := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.intLinearCombination IntegerCombinationPoint
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

end PadicSections.G.Mv
