import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ThetaLinear

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiOnPowers

open FrobeniusLevelData PsiThetaBasic

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem psi_zero : ψ (0 : X.A) = 0 := by
  have h := psi_add (X := X) 0 0
  simpa using h

theorem psi_iterate_apply_zero (M : ℕ) : ψ^[M] (0 : X.A) = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply, psi_zero, ih]

theorem psi_y_pow_of_lt_q (r : ℕ) (hr : r < X.q) : ψ (X.Dt.y ^ r) = if r = 0 then 1 else 0 := by
  have hf : (fun b : Fin X.q → X.A => ∑ i, X.Dt.si (b i) * X.Dt.y ^ (i : ℕ))
      (Pi.single (⟨r, hr⟩ : Fin X.q) 1) = X.Dt.y ^ r := by
    simp only
    rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin X.q)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  unfold PsiSemilinearData.psi
  rw [← hf, Equiv.ofBijective_symm_apply_apply]
  by_cases h0 : r = 0
  · subst h0; simp
  · rw [if_neg h0, Pi.single_apply, if_neg]
    intro h; apply h0; exact (congrArg Fin.val h).symm

theorem psi_iterate_y_pow_of_lt (hX : X.IsFrobeniusLevelData) (M r : ℕ) (hr : r < X.q ^ M) :
    ψ^[M] (X.Dt.y ^ r) = if r = 0 then 1 else 0 := by
  have hq : 0 < X.q := Nat.pos_of_ne_zero (NeZero.ne _)
  induction M generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst this; simp
  | succ M ih =>
    rw [Function.iterate_succ_apply]
    have e : X.Dt.y ^ r = X.Dt.si (X.Dt.y ^ (r / X.q)) * X.Dt.y ^ (r % X.q) := by
      rw [map_pow, PAdicIdealPowers.si_y_eq_y_pow_q hX, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e, psi_frobenius_mul, psi_y_pow_of_lt_q _ (Nat.mod_lt _ hq)]
    by_cases h0 : r % X.q = 0
    · rw [if_pos h0, mul_one, ih (r / X.q) (by
        rw [pow_succ] at hr; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr))]
      congr 1
      apply propext
      constructor
      · intro h; rw [← Nat.div_add_mod r X.q, h, h0]; simp
      · intro h; rw [h]; simp
    · rw [if_neg h0, mul_zero, psi_iterate_apply_zero, if_neg]
      intro h; apply h0; rw [h]; simp

end PsiOnPowers
end Hzk
end G
end PadicSections
