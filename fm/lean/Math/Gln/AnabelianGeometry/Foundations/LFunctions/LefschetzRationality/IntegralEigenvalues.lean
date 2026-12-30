import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.Statements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix

theorem idempotentTracePowerSum_eig_le {l : ℕ} [Fact l.Prime] {r : ℕ} (N : Matrix (Fin r) (Fin r) (PadicAlgCl l))
    (hN : ∀ i k, ‖N i k‖ ≤ 1) (v : Fin r → PadicAlgCl l) (hv : v ≠ 0) (b : PadicAlgCl l)
    (h : N *ᵥ v = b • v) : ‖b‖ ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, ‖v k‖ ≤ ‖v i‖ := by
    have : Nonempty (Fin r) := by
      by_contra hne; rw [not_nonempty_iff] at hne; exact hv (funext fun k => isEmptyElim k)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) Finset.univ_nonempty
    exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩
  have hvi : v i ≠ 0 := by
    intro h0; apply hv; funext k
    have := hi k; rw [h0, norm_zero] at this; exact norm_le_zero_iff.mp this
  have h1 : ‖(N *ᵥ v) i‖ ≤ ‖v i‖ := by
    rw [Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
    rw [norm_mul]
    calc ‖N i k‖ * ‖v k‖ ≤ 1 * ‖v i‖ := mul_le_mul (hN i k) (hi k) (norm_nonneg _) zero_le_one
      _ = ‖v i‖ := one_mul _
  rw [h, Pi.smul_apply, smul_eq_mul, norm_mul] at h1
  have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
  nlinarith

theorem exists_eigenvector_of_isRoot_charpoly {l : ℕ} [Fact l.Prime] {r : ℕ} (M : Matrix (Fin r) (Fin r) (PadicAlgCl l))
    (a : PadicAlgCl l) (ha : M.charpoly.IsRoot a) : ∃ v : Fin r → PadicAlgCl l, v ≠ 0 ∧ M *ᵥ v = a • v := by
  have hd : (Matrix.scalar (Fin r) a - M).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact ha
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv
  rw [← hv]
  simp [Matrix.scalar_apply]

theorem idempotentTracePowerSum_holds : IdempotentTracePowerSum := by
  intro l _ r T P hPP hPT hT ⟨Ti, hTTi, hTi⟩
  have hTiT : Ti * T = 1 := mul_eq_one_comm.mp hTTi
  obtain ⟨M, hM⟩ : ∃ M, M = P * T := ⟨_, rfl⟩
  have hpow : ∀ m, 1 ≤ m → M ^ m = P * T ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hM]
      · rw [pow_succ, ih hn, hM]
        have hc : T ^ n * P = P * T ^ n := (Commute.pow_left (Commute.symm hPT) n).eq
        calc P * T ^ n * (P * T) = P * (T ^ n * P) * T := by simp only [mul_assoc]
          _ = P * (P * T ^ n) * T := by rw [hc]
          _ = P * T ^ (n + 1) := by rw [← mul_assoc P P, hPP, mul_assoc, pow_succ]
  refine ⟨M.charpoly.roots.filter (· ≠ 0), ?_, ?_⟩
  · intro a ha
    rw [Multiset.mem_filter] at ha
    obtain ⟨ha, ha0⟩ := ha
    have hroot : M.charpoly.IsRoot a :=
      (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp ha
    obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_isRoot_charpoly M a hroot
    have hPv : P *ᵥ v = v := by
      have h1 : P *ᵥ (M *ᵥ v) = M *ᵥ v := by rw [Matrix.mulVec_mulVec, hM, ← mul_assoc, hPP]
      rw [hv, Matrix.mulVec_smul] at h1
      exact smul_right_injective (Fin r → PadicAlgCl l) ha0 h1
    have hTv : T *ᵥ v = a • v := by
      calc T *ᵥ v = T *ᵥ (P *ᵥ v) := by rw [hPv]
        _ = M *ᵥ v := by rw [Matrix.mulVec_mulVec, hM, hPT]
        _ = a • v := hv
    have h1 := idempotentTracePowerSum_eig_le T hT v hv0 a hTv
    have hTiv : Ti *ᵥ v = a⁻¹ • v := by
      have h3 : Ti *ᵥ (T *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec]
      rw [hTv, Matrix.mulVec_smul] at h3
      calc Ti *ᵥ v = a⁻¹ • (a • Ti *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
        _ = a⁻¹ • v := by rw [h3]
    have h2 := idempotentTracePowerSum_eig_le Ti hTi v hv0 a⁻¹ hTiv
    rw [norm_inv] at h2
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)
  · intro m hm
    rw [← hpow m hm, CharpolyPowerTrace.trace_pow_eq M m hm, ps]
    conv_lhs => rw [← Multiset.filter_add_not (· ≠ 0) M.charpoly.roots]
    rw [Multiset.map_add, Multiset.sum_add]
    have h0 : ((M.charpoly.roots.filter (fun x => ¬ x ≠ 0)).map (· ^ m)).sum = 0 := by
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      have hx0 : x = 0 := not_not.mp (Multiset.mem_filter.mp hx).2
      rw [hx0, zero_pow (by omega)]
    rw [h0, add_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections
