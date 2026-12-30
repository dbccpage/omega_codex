import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.PowerSums
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

lemma trace_cyc (X g : OddComplexMatrix n) {m k : ℕ} (hk : k < m) :
    trace (g ^ k * (X * g) * g ^ (m - 1 - k)) = trace (X * g ^ m) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← pow_add,
    ← pow_succ']
  have e : m - 1 - k + k + 1 = m := by omega
  rw [e]

def tp (m : ℕ) (g : grp n False) : ℂ := trace (g.val.val ^ m)

lemma trace_pow_eq_one_add_powerSum (m : ℕ) (g : grp n False) : tp m g = 1 + qn g m := by
  have h0 : (g ^ m).val.val 0 0 = 1 := by rw [column_zero_apply]; simp
  have hc : (g ^ m).val.val = g.val.val ^ m := rfl
  rw [hc] at h0
  unfold tp qn; rw [trace_P]
  simp only [trace, diag]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [sum_P_left, Fin.val_zero, Fin.val_succ]
  simp only [if_true, Nat.succ_ne_zero, if_false]
  rw [h0, zero_add]

section jets
variable {X : OddComplexMatrix n} (hX : IsLie X)

lemma eg_mul_val_eq_ex_mul (t : ℝ) (g : grp n False) : (eg hX t * g).val.val = ex X t * g.val.val := rfl

lemma cont_trace_pow (A : OddComplexMatrix n) (m : ℕ) : Continuous fun g : grp n False => trace (A * g.val.val ^ m) :=
  (continuous_const.mul ((continuous_subtype_val.comp continuous_subtype_val).pow m)).matrix_trace

lemma cont_trace_word (A B : OddComplexMatrix n) (k j : ℕ) :
    Continuous fun g : grp n False => trace (A * (g.val.val ^ k * (B * g.val.val) * g.val.val ^ j)) := by
  have hv : Continuous fun g : grp n False => g.val.val := continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_const.mul (((hv.pow k).mul (continuous_const.mul hv)).mul (hv.pow j))).matrix_trace

lemma hasDerivAt_trace_mul_pow (A : OddComplexMatrix n) (m : ℕ) (g : grp n False) :
    HasDerivAt (fun t => trace (A * (eg hX t * g).val.val ^ m))
      (∑ k ∈ Finset.range m, trace (A * (g.val.val ^ k * (X * g.val.val) * g.val.val ^ (m - 1 - k)))) 0 :=
  hasDerivAt_tr X A g.val.val m

theorem jet_symplecticPowerSum (m : ℕ) : Jet hX (fun g => qn g m) (fun g => (m : ℂ) * trace (X * g.val.val ^ m))
    (fun g => (m : ℂ) * ∑ k ∈ Finset.range m, trace (X * (g.val.val ^ k * (X * g.val.val) * g.val.val ^ (m - 1 - k)))) := by
  have e1 : ∀ h : grp n False, qn h m = trace (1 * h.val.val ^ m) - 1 := by
    intro h; rw [Matrix.one_mul]; have := trace_pow_eq_one_add_powerSum m h; unfold tp at this; rw [this]; ring
  have e0 : (fun g : grp n False => qn g m) = fun g => trace (1 * g.val.val ^ m) - 1 := funext e1
  refine ⟨?_, (continuous_const.mul (cont_trace_pow X m)), continuous_const.mul
    (continuous_finsetSum _ fun k _ => cont_trace_word X X k (m - 1 - k)), fun g => ?_, fun g => ?_⟩
  · rw [e0]; exact (cont_trace_pow 1 m).sub continuous_const
  · simp only [e1]
    have h := (hasDerivAt_trace_mul_pow hX 1 m g).sub_const 1
    refine h.congr_deriv ?_
    rw [Finset.sum_congr rfl fun k hk => by rw [Matrix.one_mul, trace_cyc X _ (Finset.mem_range.1 hk)]]
    simp
  · have h := (hasDerivAt_trace_mul_pow hX X m g).const_mul (m : ℂ)
    exact h

end jets

section casimir
variable (g : grp n False)

lemma casimir_sum_trace_XA_mul_pow_mul_XA_mul_pow (k j : ℕ) : ∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * g.val.val ^ k * SymplecticCasimirGenerator a * g.val.val ^ j) =
    -(qn g k * qn g j + qn g (Int.natAbs ((j : ℤ) - k))) / 2 := by
  rw [← trace_sum, ← Finset.sum_mul, sum_basis_mul_mul_basis, Matrix.smul_mul, trace_smul, Matrix.sub_mul, trace_sub,
    Matrix.smul_mul, trace_smul, J_mul_transpose_pow_mul_J, Matrix.neg_mul, trace_neg]
  have h3 : trace (ProjectionOffZeroMatrix n * star g.val.val ^ k * g.val.val ^ j) = qn g (Int.natAbs ((j : ℤ) - k)) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_pow_P_star]
  rw [h3, smul_eq_mul, smul_eq_mul]
  unfold qn; ring

lemma casimir_sum_trace_mul_trace_pow (m l : ℕ) : ∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * g.val.val ^ m) * trace (SymplecticCasimirGenerator a * g.val.val ^ l) =
    -(qn g (m + l) - qn g (Int.natAbs ((l : ℤ) - m))) / 2 := by
  have e : ∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * g.val.val ^ m) * trace (SymplecticCasimirGenerator a * g.val.val ^ l) =
      trace ((∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * g.val.val ^ m) • SymplecticCasimirGenerator a) * g.val.val ^ l) := by
    rw [Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [e, sum_trace_smul_basis, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, J_mul_transpose_pow_mul_J, Matrix.neg_mul, trace_neg]
  have h1 : ProjectionOffZeroMatrix n * g.val.val ^ m * ProjectionOffZeroMatrix n * g.val.val ^ l = ProjectionOffZeroMatrix n * g.val.val ^ (m + l) := by
    rw [Matrix.mul_assoc (ProjectionOffZeroMatrix n), P_comm_pow, ← Matrix.mul_assoc, Pmat_mul_self, Matrix.mul_assoc, ← pow_add]
  have h3 : trace (ProjectionOffZeroMatrix n * star g.val.val ^ m * g.val.val ^ l) = qn g (Int.natAbs ((l : ℤ) - m)) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_pow_P_star]
  rw [h1, h3, smul_eq_mul]
  unfold qn; ring

theorem casimir_sum_secondDeriv_symplecticPowerSum (m : ℕ) : ∑ a : SymplecticCasimirIndex n, (m : ℂ) * ∑ k ∈ Finset.range m,
    trace (SymplecticCasimirGenerator a * (g.val.val ^ k * (SymplecticCasimirGenerator a * g.val.val) * g.val.val ^ (m - 1 - k))) =
    -((m : ℂ) / 2) * ∑ k ∈ Finset.range m, (qn g k * qn g (m - k) + qn g (Int.natAbs (((m - k : ℕ) : ℤ) - k))) := by
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e : ∀ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * (g.val.val ^ k * (SymplecticCasimirGenerator a * g.val.val) * g.val.val ^ (m - 1 - k))) =
      trace (SymplecticCasimirGenerator a * g.val.val ^ k * SymplecticCasimirGenerator a * g.val.val ^ (m - k)) := by
    intro a
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']
    simp only [Matrix.mul_assoc]
  simp only [e]
  rw [casimir_sum_trace_XA_mul_pow_mul_XA_mul_pow]; ring

theorem casimir_sum_deriv_mul_powerSum (m l : ℕ) : ∑ a : SymplecticCasimirIndex n, ((m : ℂ) * trace (SymplecticCasimirGenerator a * g.val.val ^ m)) * ((l : ℂ) * trace (SymplecticCasimirGenerator a * g.val.val ^ l)) =
    -((m : ℂ) * l / 2) * (qn g (m + l) - qn g (Int.natAbs ((l : ℤ) - m))) := by
  have e : ∀ a : SymplecticCasimirIndex n, ((m : ℂ) * trace (SymplecticCasimirGenerator a * g.val.val ^ m)) * ((l : ℂ) * trace (SymplecticCasimirGenerator a * g.val.val ^ l)) =
      ((m : ℂ) * l) * (trace (SymplecticCasimirGenerator a * g.val.val ^ m) * trace (SymplecticCasimirGenerator a * g.val.val ^ l)) := fun a => by ring
  simp only [e]
  rw [← Finset.mul_sum, casimir_sum_trace_mul_trace_pow]; ring

end casimir

end ArtinGaloisProofs.SymplecticWeylMoments
