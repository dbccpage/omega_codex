import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UltrametricMatrices

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace
namespace TwistedTraceAlgebra
variable {R : Type} [CommRing R] {n : ℕ} {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}

theorem pow_col (h : Comp γ) : ∀ i, i < n + 1 → ∀ a, (γ ^ i) a 0 = if a.val = i then 1 else 0 := by
  intro i
  induction i with
  | zero => intro _ a; simp [one_apply]
  | succ i ih =>
    intro hi a
    rw [pow_succ', mul_apply, Finset.sum_eq_single ⟨i, by omega⟩]
    · rw [ih (by omega), h a _ hi]; simp
    · intro b _ hb; rw [ih (by omega), ite_eq_right fun e => hb (Fin.ext e), mul_zero]
    · simp

theorem mul_pow_col (h : Comp γ) (z : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a b : Fin (n + 1)) : (z * γ ^ b.val) a 0 = z a b := by
  simp [mul_apply, pow_col h _ b.2, Fin.val_inj]

theorem eq_sum_smul_pow_of_commute_companion (h : Comp γ) {x : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hx : Commute x γ) : x = ∑ i : Fin (n + 1), x i 0 • γ ^ i.val := by
  have c : Commute (∑ i : Fin (n + 1), x i 0 • γ ^ i.val) γ := Commute.sum_left _ _ _ fun i _ => ((Commute.refl γ).pow_left _).smul_left _
  ext a b
  rw [← mul_pow_col h x, ← mul_pow_col h (∑ i : Fin (n + 1), x i 0 • γ ^ i.val) a b, (hx.pow_right _).eq, (c.pow_right _).eq, mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [Matrix.sum_apply, pow_col h _ (Fin.is_lt _), Fin.val_inj]
end TwistedTraceAlgebra
open GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra

theorem s_comp : St_comp where
  memAdjoinOfCommute R _ m γ x h hx := by
    cases m with
    | zero => rw [Subsingleton.elim x 0]; exact zero_mem _
    | succ n =>
      rw [eq_sum_smul_pow_of_commute_companion h hx]
      exact sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) _
  last R _ m γ h a b hb := by
    nontriviality R
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨_, hb.symm⟩
    have e := γ.aeval_self_charpoly
    have l := γ.charpoly_monic.coeff_natDegree
    rw [aeval_eq_sum_range, Finset.sum_range_succ, l] at e
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at e
    have e := congrFun₂ e a 0
    rw [Matrix.add_apply, one_smul, Matrix.sum_apply, Finset.sum_eq_single a.val, show γ ^ (n + 1) = γ * γ ^ b.val by rw [← pow_succ', hb], mul_pow_col h] at e
    · rw [Matrix.smul_apply, pow_col h _ a.2] at e
      simpa [eq_neg_iff_add_eq_zero, add_comm] using e
    · intro i hi hia
      rw [Matrix.smul_apply, pow_col h _ (Finset.mem_range.1 hi), ite_eq_right hia.symm, smul_zero]
    · simp [a.2]
  conjugation₂ K _ m x hx := by
    cases m with
    | zero => exact ⟨1, fun a => a.elim0⟩
    | succ n =>
      obtain ⟨g, hg⟩ := GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds.companion (by omega) x hx one_ne_zero
      exact ⟨g, fun a b hb => by rw [hg, of_apply, ite_eq_right hb.ne]⟩

end GeneralLinearForms.TwistedTrace
