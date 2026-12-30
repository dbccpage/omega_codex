import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.OpenCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockInducedRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem rx (M : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) 𝕜) (a b : Fin i ⊕ Fin l) : (reindex finSumFinEquiv finSumFinEquiv M) (finSumFinEquiv a) (finSumFinEquiv b) = M a b := by
  simp [Matrix.reindex_apply]

theorem blockDiag_mul (a a' : GL (Fin i) 𝕜) (d d' : GL (Fin l) 𝕜) : bl (a * a') (d * d') = bl a d * bl a' d' := by
  apply Units.ext
  simp [bl, Matrix.fromBlocks_multiply]

theorem uni_hi (u : Fin i → Fin l → 𝕜) : Uni (hi u) := by
  intro a b hba
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
  show (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1)) _ _ = _
  rw [rx]
  simp only [finSumFinEquiv.injective.eq_iff]
  rcases sa with a' | a' <;> rcases sb with b' | b'
  · simp [Matrix.one_apply]
  · exfalso
    have h : (Fin.natAdd i b').val ≤ (Fin.castAdd l a').val := hba
    simp at h; omega
  · simp
  · simp [Matrix.one_apply]

theorem unipotent_blockDiag_one_left (y : GL (Fin l) 𝕜) (hy : Uni y) : Uni (bl (1 : GL (Fin i) 𝕜) y) := by
  intro a b hba
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
  show (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) 𝕜).val 0 0 y.val)) _ _ = _
  rw [rx]
  simp only [finSumFinEquiv.injective.eq_iff]
  rcases sa with a' | a' <;> rcases sb with b' | b'
  · simp [Matrix.one_apply]
  · simp
  · simp
  · have h : (Fin.natAdd i b').val ≤ (Fin.natAdd i a').val := hba
    have h' : b' ≤ a' := by simp at h; exact h
    simp [hy a' b' h']

theorem blockDiag_torusDiag_append (t : Fin i → 𝕜ˣ) (t' : Fin l → 𝕜ˣ) : bl (dg t) (dg t') = dg (Fin.append t t') := by
  apply Units.ext
  ext a b
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
  show (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (dg t).val 0 0 (dg t').val)) _ _ = (diagonal fun j => ((Fin.append t t') j).val) _ _
  rw [rx, Matrix.diagonal_apply]
  simp only [finSumFinEquiv.injective.eq_iff]
  rcases sa with a' | a' <;> rcases sb with b' | b'
  · simp [dg, Matrix.diagonal_apply]
  · simp
  · simp
  · simp [dg, Matrix.diagonal_apply]

theorem torusDiag_fun_one {n : ℕ} : dg (fun _ : Fin n => (1 : 𝕜ˣ)) = 1 := by
  apply Units.ext; simp [dg]

theorem gl1 (t : GL (Fin 1) 𝕜) : t = dg fun _ => dt t := by
  apply Units.ext
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  show t.val 0 0 = (diagonal fun _ : Fin 1 => (dt t).val) 0 0
  rw [Matrix.diagonal_apply_eq]
  show t.val 0 0 = t.val.det
  simp

theorem modulusPow_mul_modulusPow (t : 𝕜) (s s' : ℂ) : mp t s * mp t s' = mp t (s + s') := by
  simp only [mp, ← Complex.exp_add]; congr 1; ring

theorem mp0 (t : 𝕜) : mp t 0 = 1 := by simp [mp]
theorem modulusPow_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]

end GeneralLinearForms.Proofs₂.BlockInducedRestriction
