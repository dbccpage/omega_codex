import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer

set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator

namespace ArtinGaloisProofs.e_jordan

variable {n : ℕ}

theorem norm_mul_unitary_matrix (x u : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖x * u‖ = ‖x‖ :=
  CStarRing.norm_mul_coe_unitary x ⟨u, hu⟩

theorem norm_unitary_mul_matrix (u x : Matrix (Fin n) (Fin n) ℂ) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    ‖u * x‖ = ‖x‖ :=
  CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ x

theorem nss (K : Subgroup (GL (Fin n) ℂ)) [Finite K]
    (hK : ∀ k ∈ K, ‖((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1) :
    ∀ k ∈ K, k = 1 := by
  classical
  have := Fintype.ofFinite K
  set N : ℕ := Fintype.card K with hNdef
  have hN : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Matrix (Fin n) (Fin n) ℂ := ∑ k : K, ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
    with hS
  have hmul : ∀ h ∈ K, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * S = S := by
    intro h hh
    rw [hS, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : K)) _ _ (fun k => by simp)
  set p : Matrix (Fin n) (Fin n) ℂ := ((N:ℂ)⁻¹) • S with hp_def
  have hp : ∀ h ∈ K, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * p = p := by
    intro h hh
    rw [hp_def, Matrix.mul_smul, hmul h hh]
  have hSp : S * p = (N:ℂ) • p := by
    rw [hS, Finset.sum_mul, Finset.sum_congr rfl (fun (k : K) _ => hp (k : GL (Fin n) ℂ) k.prop),
      Finset.sum_const, Finset.card_univ, ← hNdef, ← Nat.cast_smul_eq_nsmul ℂ]
  have hpp : p * p = p := by
    calc p * p = ((N:ℂ)⁻¹) • (S * p) := by rw [hp_def, Matrix.smul_mul]
      _ = p := by rw [hSp, smul_smul, inv_mul_cancel₀ hNc, one_smul]
  set q : Matrix (Fin n) (Fin n) ℂ := 1 - p with hq_def
  have hqq : q * q = q := by
    rw [hq_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpp, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have hq : q = ((N:ℂ)⁻¹) • ∑ k : K, (1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← hS, ← hp_def, hq_def]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, ← hNdef, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hNc, one_smul]
  have hqn : ‖q‖ < 1 := by
    rw [hq, norm_smul]
    have h1 : ‖∑ k : K, (1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))‖ < N := by
      calc _ ≤ ∑ k : K, ‖1 - ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ := norm_sum_le _ _
        _ < ∑ _k : K, (1:ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro k _
          rw [norm_sub_rev]
          exact hK k k.2
        _ = N := by simp [hNdef]
    have h2 : ‖((N:ℂ)⁻¹)‖ = (N:ℝ)⁻¹ := by simp
    rw [h2]
    calc (N:ℝ)⁻¹ * _ < (N:ℝ)⁻¹ * N := by gcongr
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hq0 : q = 0 := by
    have h1 : ‖q‖ ≤ ‖q‖ * ‖q‖ := by
      calc ‖q‖ = ‖q * q‖ := by rw [hqq]
        _ ≤ ‖q‖ * ‖q‖ := norm_mul_le _ _
    have : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
    exact norm_eq_zero.1 this
  have hp1 : p = 1 := by
    rw [hq_def, sub_eq_zero] at hq0
    exact hq0.symm
  intro k hk
  apply Units.ext
  rw [Units.val_one, ← Matrix.mul_one ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ), ← hp1,
    hp k hk]

end ArtinGaloisProofs.e_jordan
