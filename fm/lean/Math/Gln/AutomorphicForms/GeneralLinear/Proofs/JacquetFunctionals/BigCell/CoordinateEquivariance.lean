import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma inc_l {k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) (a : Fin n) (d : Fin k) : (inc 𝕜 (n + 1) n * M) a.castSucc d = M a d := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [inc]
  · intro c _ hc
    have : a.val ≠ c.val := fun e => hc (Fin.ext e.symm)
    simp [inc, this]
  · simp

lemma inc_l0 {k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) (d : Fin k) : (inc 𝕜 (n + 1) n * M) (Fin.last n) d = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : n ≠ c.val := (ne_of_lt c.2).symm
  simp [inc, this]

lemma inc_r {k : ℕ} (M : Matrix (Fin k) (Fin n) 𝕜) (a : Fin k) (d : Fin n) : (M * (inc 𝕜 (n + 1) n)ᵀ) a d.castSucc = M a d := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp [inc]
  · intro c _ hc
    have : d.val ≠ c.val := fun e => hc (Fin.ext e.symm)
    simp [inc, this]
  · simp

lemma inc_r0 {k : ℕ} (M : Matrix (Fin k) (Fin n) 𝕜) (a : Fin k) : (M * (inc 𝕜 (n + 1) n)ᵀ) a (Fin.last n) = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  have : n ≠ c.val := (ne_of_lt c.2).symm
  simp [inc, this]

lemma up_val (h : GL (Fin n) 𝕜) : (up (Nat.le_succ n) h).val = 1 + inc 𝕜 (n + 1) n * (h.val - 1) * (inc 𝕜 (n + 1) n)ᵀ := rfl

theorem main : FirstRowUnipotentEntries → FirstRowCellCoordinates → FirstRowCellCoordinates₂ := by
  intro hU hC 𝕜 _ n h x
  obtain ⟨-, -, -, hs1, hs2, -, -⟩ := hU 𝕜 n
  set A := up (Nat.le_succ n) h with hA
  have r1 : ∀ (a : Fin (n + 1)) (b : Fin n), (A * sg (n + 1)).val a b.succ = A.val a b.castSucc := by
    intro a b
    have := hs1 (A * sg (n + 1)) a b
    rw [mul_inv_cancel_right] at this
    exact this.symm
  have r2 : ∀ a : Fin (n + 1), (A * sg (n + 1)).val a 0 = A.val a (Fin.last n) := by
    intro a
    have := hs2 (A * sg (n + 1)) a
    rw [mul_inv_cancel_right] at this
    exact this.symm
  have u1 : A.val (Fin.last n) (Fin.last n) = 1 := by
    rw [hA, up_val, Matrix.add_apply, inc_r0]; simp
  have u2 : ∀ b : Fin n, A.val (Fin.last n) b.castSucc = 0 := by
    intro b
    rw [hA, up_val, Matrix.add_apply, inc_r, inc_l0]
    have : Fin.last n ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
    simp [Matrix.one_apply, this]
  have u3 : ∀ a b : Fin n, A.val a.castSucc b.castSucc = h.val a b := by
    intro a b
    rw [hA, up_val, Matrix.add_apply, inc_r, inc_l]
    simp [Matrix.one_apply, Fin.castSucc_inj]
  have v0 : (A * sg (n + 1)).val (Fin.last n) 0 = 1 := by rw [r2, u1]
  have hv : (A * sg (n + 1)).val (Fin.last n) 0 ≠ 0 := by rw [v0]; exact one_ne_zero
  obtain ⟨c1, -, -, c4⟩ := hC 𝕜 n (A * sg (n + 1)) hv
  obtain ⟨d1, d2, d3⟩ := c4 x
  have hcx : cx (A * sg (n + 1)) = 0 := by
    funext j
    unfold cx
    rw [r1, u2]; simp
  refine ⟨by rw [d1, v0], by rw [d2, hcx, zero_add], ?_⟩
  rw [d3]
  apply Units.ext
  ext a b
  rw [c1, hcx, r1, u3]; simp

end GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance
