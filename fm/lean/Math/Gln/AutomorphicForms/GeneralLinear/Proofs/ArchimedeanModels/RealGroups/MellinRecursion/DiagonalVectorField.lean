import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FirstRowVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinDiagonalVectorField
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem blockDiagonal_mul_one₂ (a b : GL (Fin 1) 𝕜) : (bl (a * b) 1 : GL (Fin (1 + l)) 𝕜) = bl a 1 * bl b 1 :=
  Units.ext (by simp [bl, fromBlocks_multiply])

theorem blockDiagonal_exp_single (c : 𝕜) : (bl (Matrix.isUnit_exp (single (0 : Fin 1) 0 c)).unit 1 : GL (Fin (1 + l)) 𝕜) = (Matrix.isUnit_exp (single (i0 : Fin (1 + l)) i0 c)).unit := by
  refine Units.ext ?_
  have e1 : single (0 : Fin 1) 0 c = diagonal (Pi.single 0 c) := (diagonal_single 0 c).symm
  have e2 : single (i0 : Fin (1 + l)) i0 c = diagonal (Pi.single i0 c) := (diagonal_single i0 c).symm
  rw [IsUnit.unit_spec, e2, Matrix.exp_diagonal]
  simp only [bl, IsUnit.unit_spec, e1, Matrix.exp_diagonal]
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [i0, Pi.coe_exp]
  · have h2 : (Fin.castAdd l i : Fin (1 + l)) ≠ Fin.natAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    simp [diagonal_apply_ne _ h2]
  · have h2 : (Fin.natAdd 1 i : Fin (1 + l)) ≠ Fin.castAdd l j := by
      intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this
    simp [diagonal_apply_ne _ h2]
  · have h2 : (Fin.natAdd 1 i : Fin (1 + l)) ≠ i0 := by
      intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, i0] at this
    by_cases h : i = j
    · subst h; simp [Pi.coe_exp, Pi.single_eq_of_ne h2]
    · have h3 : (Fin.natAdd 1 i : Fin (1 + l)) ≠ Fin.natAdd 1 j := fun e => h (Fin.natAdd_injective _ _ e)
      simp [diagonal_apply_ne _ h3, Matrix.one_apply_ne h]

def J (x : Fin 1 → Fin 1 → 𝕜) : Fin (1 + l) → Fin (1 + l) → 𝕜 := fun a b => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of x) 0 0 (1 : Matrix (Fin l) (Fin l) 𝕜)) a b

theorem J_smooth : ContDiff ℝ ∞ (J : (Fin 1 → Fin 1 → 𝕜) → Fin (1 + l) → Fin (1 + l) → 𝕜) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · simp only [J, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁, of_apply]
    exact (contDiff_apply ℝ 𝕜 j).comp (contDiff_apply ℝ (Fin 1 → 𝕜) i)
  · simp only [J, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
    exact contDiff_const
  · simp only [J, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁]
    exact contDiff_const
  · simp only [J, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
    exact contDiff_const

theorem J_det (x : Fin 1 → Fin 1 → 𝕜) : (of (J (l := l) x)).det = (of x).det := by
  have : of (J (l := l) x) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of x) 0 0 (1 : Matrix (Fin l) (Fin l) 𝕜)) := rfl
  rw [this, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem main : UpperBlockRestrictionSmooth := by
  intro 𝕜 _ l Λ hΛ
  refine ⟨fun g => ?_, fun β h => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hΛ (bl g 1)
    refine ⟨fun x => Φ (J x), h1.comp J_smooth.contDiffOn (fun x hx => ?_), fun h => ?_⟩
    · show (of (J x)).det ≠ 0
      rw [J_det]; exact hx
    · simp only [MonoidHom.id_apply]
      rw [blockDiagonal_mul_one₂]
      exact h2 (bl h 1)
  · simp only [fld, lie, MonoidHom.id_apply]
    congr 1
    funext t
    rw [blockDiagonal_mul_one₂]
    congr 2
    have := blockDiagonal_exp_single (l := l) ((t : 𝕜) * (if β then (RCLike.I : 𝕜) else 1))
    simpa only [smul_single, smul_eq_mul] using this

end GeneralLinearForms.Proofs₂.MellinDiagonalVectorField
