import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.Main

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def UpperRowMatrix₃ (u : Fin 1 → Fin l → 𝕜) : Matrix (Fin (1 + l)) (Fin (1 + l)) 𝕜 := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (of u) 0 0)

theorem hi_val (u : Fin 1 → Fin l → 𝕜) : (hi u).val = 1 + UpperRowMatrix₃ u := by
  have e : (1 : Matrix (Fin (1 + l)) (Fin (1 + l)) 𝕜) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 1) := by
    rw [fromBlocks_one]; simp
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1) = _
  rw [e, UpperRowMatrix₃]
  simp only [reindex_apply]
  ext a b
  simp only [Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with x | x <;> rcases finSumFinEquiv.symm b with y | y <;> simp

theorem hi_add (u u' : Fin 1 → Fin l → 𝕜) : hi (u + u') = hi u * hi u' := by
  apply Units.ext
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of (u + u')) 0 1) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1) * reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u') 0 1)
  simp [fromBlocks_multiply, add_comm]

theorem hi_zero : hi (0 : Fin 1 → Fin l → 𝕜) = 1 := by
  apply Units.ext
  rw [hi_val]
  simp [UpperRowMatrix₃]

theorem a1_hi (t : 𝕜ˣ) (w : Fin 1 → Fin l → 𝕜) : a1 t * hi w = hi (t.val • w) * a1 t := by
  apply Units.ext
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (dg fun _ : Fin 1 => t).val 0 0 (1 : GL (Fin l) 𝕜).val) * reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of w) 0 1) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of (t.val • w)) 0 1) * reindex finSumFinEquiv finSumFinEquiv (fromBlocks (dg fun _ : Fin 1 => t).val 0 0 (1 : GL (Fin l) 𝕜).val)
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  congr 1
  congr 1
  · simp
  · ext a b
    simp [dg, diagonal_mul]
  · simp
  · simp

theorem Xm_castAdd_natAdd (u : Fin 1 → Fin l → 𝕜) (a : Fin 1) (c : Fin l) : UpperRowMatrix₃ u (Fin.castAdd l a) (Fin.natAdd 1 c) = u a c := by simp [UpperRowMatrix₃]
theorem Xm_castAdd_castAdd (u : Fin 1 → Fin l → 𝕜) (a a' : Fin 1) : UpperRowMatrix₃ u (Fin.castAdd l a) (Fin.castAdd l a') = 0 := by simp [UpperRowMatrix₃]
theorem Xm_natAdd_eq_zero (u : Fin 1 → Fin l → 𝕜) (c : Fin l) (b : Fin (1 + l)) : UpperRowMatrix₃ u (Fin.natAdd 1 c) b = 0 := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective b
  rcases x with x | x <;> simp [UpperRowMatrix₃]

theorem Xm_eq_sum_single (u : Fin 1 → Fin l → 𝕜) : UpperRowMatrix₃ u = ∑ b, single i0 (ArchimedeanModels.lw b) (u 0 b) := by
  ext a b
  rw [Matrix.sum_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  rcases x with x | x <;> rcases y with y | y
  · simp only [finSumFinEquiv_apply_left, Xm_castAdd_castAdd]
    symm; apply Finset.sum_eq_zero; intro c _
    rw [single_apply, if_neg]
    rintro ⟨-, h⟩
    have := congrArg Fin.val h
    simp [ArchimedeanModels.lw] at this
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Xm_castAdd_natAdd]
    rw [Finset.sum_eq_single y]
    · rw [single_apply, if_pos ⟨by rw [Subsingleton.elim x 0]; rfl, rfl⟩, Subsingleton.elim x 0]
    · intro c _ hc
      rw [single_apply, if_neg]
      rintro ⟨-, h⟩
      apply hc
      have := congrArg Fin.val h
      simp [ArchimedeanModels.lw] at this
      exact Fin.ext this
    · simp
  · simp only [finSumFinEquiv_apply_right, Xm_natAdd_eq_zero]
    symm; apply Finset.sum_eq_zero; intro c _
    rw [single_apply, if_neg]
    rintro ⟨h, -⟩
    have := congrArg Fin.val h
    simp [i0] at this
    omega
  · simp only [finSumFinEquiv_apply_right, Xm_natAdd_eq_zero]
    symm; apply Finset.sum_eq_zero; intro c _
    rw [single_apply, if_neg]
    rintro ⟨h, -⟩
    have := congrArg Fin.val h
    simp [i0] at this
    omega

theorem sup_hi (hl : 0 < l) (u : Fin 1 → Fin l → 𝕜) : sup 0 (hi u) = u 0 ⟨0, hl⟩ := by
  unfold sup
  rw [hi_val, Fin.sum_univ_add]
  have h2 : ∑ c : Fin l, ∑ b : Fin (1 + l), (if 0 ≤ (Fin.natAdd 1 c).val ∧ (Fin.natAdd 1 c).val + 1 = b.val then (1 + UpperRowMatrix₃ u) (Fin.natAdd 1 c) b else 0) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro b _
    split_ifs with h
    · rw [Matrix.add_apply, Xm_natAdd_eq_zero, add_zero, one_apply_ne]
      intro e; rw [← e] at h; omega
    · rfl
  rw [h2, add_zero, Fin.sum_univ_one, Fin.sum_univ_add, Fin.sum_univ_one]
  rw [if_neg (by simp), zero_add, Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
  · rw [if_pos (by simp), Matrix.add_apply, Xm_castAdd_natAdd, one_apply_ne, zero_add]
    intro e
    have := congrArg Fin.val e
    simp at this
  · intro c _ hc
    rw [if_neg]
    rintro ⟨-, h⟩
    apply hc
    apply Fin.ext
    simp at h
    omega
  · simp

end GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
