import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.MatrixIdentities
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.RootOfUnityNearOne

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Matrix

theorem unipotentOfConjPow_holds : UnipotentOfConjPow := by
  intro l _ E _ _ _ q hq A B hdet hA hconj
  let j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l := IsAlgClosed.lift
  set M : Matrix (Fin 2) (Fin 2) E := (A : Matrix (Fin 2) (Fin 2) E) with hM
  set t := trace M with ht
  have hch := sq_eq_trace_smul_sub_det_smul_one M
  rw [hdet, one_smul] at hch
  have hrec : ∀ n : ℕ, trace (M ^ (n + 2)) = t * trace (M ^ (n + 1)) - trace (M ^ n) := by
    intro n
    rw [pow_add, hch, mul_sub, mul_smul_comm, mul_one, ← pow_succ, trace_sub, trace_smul, smul_eq_mul]
  have htq : trace (M ^ q) = t := by
    have := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) E => trace (X : Matrix (Fin 2) (Fin 2) E)) hconj
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Matrix.trace_units_conj] at this
    exact this.symm
  obtain ⟨a, ha⟩ : ∃ a : FunctionFieldLFunctionRoots.EllAdicAlgClosure l, 1 * (a * a) + (-(j t)) * a + 1 = 0 := by
    refine exists_quadratic_eq_zero one_ne_zero ?_
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim 1 (-(j t)) (1 : FunctionFieldLFunctionRoots.EllAdicAlgClosure l))
    exact ⟨s, hs⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hat : a + a⁻¹ = j t := by
    have : a * (a + a⁻¹ - j t) = 0 := by linear_combination ha + hab
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)
  have hjp : ∀ n : ℕ, j (trace (M ^ n)) = a ^ n + a⁻¹ ^ n ∧
      j (trace (M ^ (n + 1))) = a ^ (n + 1) + a⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Matrix.trace_one]; norm_num; exact map_ofNat j 2
      · simp only [zero_add, pow_one]; rw [← hat]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hrec, map_sub, map_mul, ih.1, ih.2, ← hat]
      linear_combination (a ^ n + a⁻¹ ^ n) * hab
  have heq : a ^ q + a⁻¹ ^ q = a + a⁻¹ := by
    rw [← (hjp q).1, htq, hat]
  have hpq : a ^ q * a⁻¹ ^ q = 1 := by rw [← mul_pow, hab, one_pow]
  have hfac : (a ^ q - a) * (a ^ (q + 1) - 1) = 0 := by
    linear_combination (a ^ (q + 1)) * heq - a * hpq + a ^ q * hab
  obtain ⟨N, hN, haN⟩ : ∃ N, 0 < N ∧ a ^ N = 1 := by
    rcases mul_eq_zero.1 hfac with h | h
    · refine ⟨q - 1, by omega, ?_⟩
      have h' : a ^ (q - 1) * a = 1 * a := by
        rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul]; exact sub_eq_zero.1 h
      exact mul_right_cancel₀ ha0 h'
    · exact ⟨q + 1, by omega, sub_eq_zero.1 h⟩
  have hna : ‖a‖ = 1 := FunctionFieldLFunctionRoots.norm_eq_one_of_pow_eq_one_of_pos a N hN haN
  have h00 := FunctionFieldLFunctionRoots.norm_le_pow_of_inPowMulIntegralClosure l 3 j _ (hA 0 0)
  have h11 := FunctionFieldLFunctionRoots.norm_le_pow_of_inPowMulIntegralClosure l 3 j _ (hA 1 1)
  have ht2 : ‖j t - 2‖ ≤ ‖(l : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)‖ ^ 3 := by
    have e : j t - 2 = j (M 0 0 - (1 : Matrix (Fin 2) (Fin 2) E) 0 0) +
        j (M 1 1 - (1 : Matrix (Fin 2) (Fin 2) E) 1 1) := by
      rw [ht, Matrix.trace_fin_two]; simp; ring
    rw [e]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h00 h11)
  have hsq : (a - 1) ^ 2 = a * (j t - 2) := by linear_combination ha
  have hl0 : 0 < ‖(l : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)‖ := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_pos l
  have hl1 : ‖(l : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)‖ < 1 := FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_lt_one l
  have hlt : ‖a - 1‖ < ‖(l : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)‖ := by
    have h2 : ‖a - 1‖ ^ 2 < ‖(l : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)‖ ^ 2 := by
      rw [← norm_pow, hsq, norm_mul, hna, one_mul]
      refine lt_of_le_of_lt ht2 ?_
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (by positivity) hl1
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have ha1 := rootOfUnity_eq_one_of_norm_lt a N hN haN hlt
  have ht2' : t = 2 := by
    apply j.toRingHom.injective
    change j t = j 2
    rw [← hat, ha1, map_ofNat]; norm_num
  have e : (M - 1) ^ 2 = M ^ 2 - (2 : E) • M + 1 := by
    rw [sq, sq, two_smul]; noncomm_ring
  rw [e, hch, ← ht, ht2']
  abel

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
