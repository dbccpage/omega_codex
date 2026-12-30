import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace Ideal

variable {R : Type*} [CommRing R] {I I' J : Ideal R}

def IsReduction (J I : Ideal R) : Prop := J ≤ I ∧ ∃ n : ℕ, I ^ (n + 1) = J * I ^ n

noncomputable def reductionNumber (J I : Ideal R) : ℕ := sInf {n : ℕ | I ^ (n + 1) = J * I ^ n}

theorem IsReduction.pow_add_eq (h : J.IsReduction I) {n : ℕ} (le : J.reductionNumber I ≤ n)
    (l : ℕ) : I ^ (l + n) = J ^ l * I ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  set r := J.reductionNumber I
  have step : I ^ (r + 1) = J * I ^ r := Nat.sInf_mem (s := {n | I ^ (n + 1) = J * I ^ n}) h.2
  induction l with
  | zero => simp
  | succ l ih =>
    calc I ^ (l + 1 + (r + m)) = I ^ (r + 1) * I ^ (l + m) := by ring
      _ = J * I ^ (l + (r + m)) := by rw [step, mul_assoc, ← pow_add, add_left_comm]
      _ = J ^ (l + 1) * I ^ (r + m) := by rw [ih, pow_succ', mul_assoc]

private theorem pow_mul_pow_le {K : Ideal R} {n i j N : ℕ} (eq : I ^ (n + 1) = J * I ^ n)
    (le : I ≤ K) (le' : I' ≤ K) (many : n < i) (total : i + j = N + 1) :
    I ^ i * I' ^ j ≤ J * K ^ N := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt many
  obtain rfl : N = n + c + j := by omega
  calc I ^ (n + c + 1) * I' ^ j = I ^ (n + 1) * I ^ c * I' ^ j := by ring
    _ ≤ J * K ^ n * K ^ c * K ^ j := by grw [eq, le, le']
    _ = J * K ^ (n + c + j) := by ring

theorem IsReduction.sup (h : J.IsReduction I) (h' : J.IsReduction I') :
    J.IsReduction (I ⊔ I') := by
  obtain ⟨le, n, eq⟩ := h
  obtain ⟨-, n', eq'⟩ := h'
  have le_sup : J ≤ I ⊔ I' := le.trans le_sup_left
  refine ⟨le_sup, n + n', le_antisymm ?_ (by grw [pow_succ', le_sup])⟩
  have term (i : ℕ) (hi : i ≤ n + n' + 1) :
      I ^ i * I' ^ (n + n' + 1 - i) ≤ J * (I ⊔ I') ^ (n + n') := by
    obtain many | few := lt_or_ge n i
    · exact pow_mul_pow_le eq le_sup_left le_sup_right many (by omega)
    · rw [mul_comm]
      exact pow_mul_pow_le eq' le_sup_right le_sup_left (by omega) (by omega)
  rw [← add_eq_sup, add_pow, sum_eq_sup]
  exact Finset.sup_le fun i hi ↦ mul_le_left.trans (term i (Finset.mem_range_succ_iff.1 hi))

variable (J) in
def integralClosure : Ideal R := sSup {I | J.IsReduction I}

theorem IsReduction.le_integralClosure (h : J.IsReduction I) : I ≤ J.integralClosure := le_sSup h

theorem IsReduction.refl : J.IsReduction J := ⟨le_rfl, 0, by simp⟩

theorem le_integralClosure : J ≤ J.integralClosure := IsReduction.refl.le_integralClosure

theorem isReduction_integralClosure [IsNoetherianRing R] : J.IsReduction J.integralClosure :=
  CompleteLattice.WellFoundedGT.isSupClosedCompact _ inferInstance {I | J.IsReduction I} ⟨J, .refl⟩
    fun _ h _ h' ↦ h.sup h'

end Ideal
