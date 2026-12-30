import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.BlockDeterminant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerBlockRestriction
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank (exp_sq0)

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def BB (D : Matrix (Fin l) (Fin l) 𝕜) : Matrix (Fin (1 + l)) (Fin (1 + l)) 𝕜 :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 D)

theorem lowerBlock_apply_top_left (D : Matrix (Fin l) (Fin l) 𝕜) (i j : Fin 1) : BB D (Fin.castAdd l i) (Fin.castAdd l j) = 1 := by
  obtain rfl := Subsingleton.elim i j
  simp [BB]
theorem blockOne_castAdd_natAdd (D : Matrix (Fin l) (Fin l) 𝕜) (i : Fin 1) (j : Fin l) : BB D (Fin.castAdd l i) (Fin.natAdd 1 j) = 0 := by simp [BB]
theorem blockOne_natAdd_castAdd (D : Matrix (Fin l) (Fin l) 𝕜) (i : Fin l) (j : Fin 1) : BB D (Fin.natAdd 1 i) (Fin.castAdd l j) = 0 := by simp [BB]
theorem blockOne_natAdd_natAdd (D : Matrix (Fin l) (Fin l) 𝕜) (i j : Fin l) : BB D (Fin.natAdd 1 i) (Fin.natAdd 1 j) = D i j := by simp [BB]

theorem cn (i : Fin 1) (j : Fin l) : (Fin.castAdd l i : Fin (1 + l)) ≠ Fin.natAdd 1 j := by
  intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega

theorem nn {i j : Fin l} : (Fin.natAdd 1 i : Fin (1 + l)) = Fin.natAdd 1 j ↔ i = j :=
  ⟨fun e => Fin.natAdd_injective _ _ e, fun e => e ▸ rfl⟩

theorem BB_exp_single (a b : Fin l) (c : 𝕜) : BB (NormedSpace.exp (single a b c)) = NormedSpace.exp (single (lw a) (lw b) c) := by
  by_cases h : a = b
  · subst h
    have e1 : single a a c = diagonal (Pi.single a c) := (diagonal_single a c).symm
    have e2 : single (lw a : Fin (1 + l)) (lw a) c = diagonal (Pi.single (lw a) c) := (diagonal_single _ c).symm
    rw [e1, e2, Matrix.exp_diagonal, Matrix.exp_diagonal]
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [lowerBlock_apply_top_left]
      obtain rfl := Subsingleton.elim i j
      simp [Pi.coe_exp, Pi.single_eq_of_ne (cn i a), ArchimedeanModels.lw]
    · rw [blockOne_castAdd_natAdd, diagonal_apply_ne _ (cn i j)]
    · rw [blockOne_natAdd_castAdd, diagonal_apply_ne _ (cn j i).symm]
    · rw [blockOne_natAdd_natAdd]
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a
        · subst hia; simp [Pi.coe_exp, ArchimedeanModels.lw]
        · simp [Pi.coe_exp, ArchimedeanModels.lw, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (fun e => hia (nn.1 e))]
      · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ (fun e => hij (nn.1 e))]
  · have h' : (lw b : Fin (1 + l)) ≠ lw a := fun e => h (nn.1 e).symm
    rw [exp_sq0 _ (single_mul_single_of_ne _ _ _ _ (Ne.symm h) _), exp_sq0 _ (single_mul_single_of_ne _ _ _ _ h' _)]
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [lowerBlock_apply_top_left]
      obtain rfl := Subsingleton.elim i j
      simp [single_apply, ArchimedeanModels.lw, (cn i a).symm]
    · rw [blockOne_castAdd_natAdd]; simp [single_apply, ArchimedeanModels.lw, (cn i a).symm, cn i j]
    · rw [blockOne_natAdd_castAdd]; simp [single_apply, ArchimedeanModels.lw, (cn j b).symm, (cn j i).symm]
    · rw [blockOne_natAdd_natAdd]; simp [single_apply, ArchimedeanModels.lw, nn, one_apply]

theorem blockOneEmbedding_exp_single (a b : Fin l) (c : 𝕜) : blockOneEmbedding (Matrix.isUnit_exp (single a b c)).unit = (Matrix.isUnit_exp (single (lw a) (lw b) c)).unit :=
  Units.ext (BB_exp_single a b c)

theorem lowerBlock_exp_single_unit (p : Fin l × Fin l × Bool) (t : ℝ) :
    blockOneEmbedding (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit =
      (Matrix.isUnit_exp ((t : 𝕜) • single (lw p.1) (lw p.2.1) (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit := by
  have := blockOneEmbedding_exp_single p.1 p.2.1 ((t : 𝕜) * (if p.2.2 then (RCLike.I : 𝕜) else 1))
  simpa only [smul_single, smul_eq_mul] using this

theorem size_lowerBlock {C : ℝ} (hC : 1 ≤ C) {g : GL (Fin l) 𝕜} (h : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C (blockOneEmbedding g : GL (Fin (1 + l)) 𝕜) := by
  have key : ∀ D : Matrix (Fin l) (Fin l) 𝕜, (∀ a b, ‖D a b‖ ≤ C) → ∀ a b, ‖BB D a b‖ ≤ C := by
    intro D hD i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [lowerBlock_apply_top_left]; simpa using hC
    · rw [blockOne_castAdd_natAdd]; simp; linarith
    · rw [blockOne_natAdd_castAdd]; simp; linarith
    · rw [blockOne_natAdd_natAdd]; exact hD i j
  intro a b
  refine ⟨key g.val (fun a b => (h a b).1) a b, ?_⟩
  have : (blockOneEmbedding g : GL (Fin (1 + l)) 𝕜).inv = BB g.inv := by
    show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin 1) 𝕜).inv 0 0 g.inv) = _
    rfl
  rw [this]
  exact key g.inv (fun a b => (h a b).2) a b

def J (x : Fin l → Fin l → 𝕜) : Fin (1 + l) → Fin (1 + l) → 𝕜 := fun a b => BB (of x) a b

theorem J_smooth : ContDiff ℝ ∞ (J : (Fin l → Fin l → 𝕜) → Fin (1 + l) → Fin (1 + l) → 𝕜) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · simp only [J, lowerBlock_apply_top_left]; exact contDiff_const
  · simp only [J, blockOne_castAdd_natAdd]; exact contDiff_const
  · simp only [J, blockOne_natAdd_castAdd]; exact contDiff_const
  · simp only [J, blockOne_natAdd_natAdd, of_apply]
    exact (contDiff_apply ℝ 𝕜 j).comp (contDiff_apply ℝ (Fin l → 𝕜) i)

theorem J_det (x : Fin l → Fin l → 𝕜) : (of (J x)).det = (of x).det := by
  have : of (J x) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (of x)) := rfl
  rw [this, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem smoothAt_comp_blockOneEmbedding {f : GL (Fin (1 + l)) 𝕜 → ℂ} (hf : SmoothAt (MonoidHom.id _) f) : SmoothAt (MonoidHom.id _) fun h : GL (Fin l) 𝕜 => f (blockOneEmbedding h) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hf (blockOneEmbedding g)
  refine ⟨fun x => Φ (J x), h1.comp J_smooth.contDiffOn (fun x hx => ?_), fun h => ?_⟩
  · show (of (J x)).det ≠ 0
    rw [J_det]; exact hx
  · simp only [MonoidHom.id_apply]
    rw [map_mul]
    exact h2 (blockOneEmbedding h)

theorem realField_comp_blockOneEmbedding (f : GL (Fin (1 + l)) 𝕜 → ℂ) (p : Fin l × Fin l × Bool) (h : GL (Fin l) 𝕜) :
    fld p (fun h : GL (Fin l) 𝕜 => f (blockOneEmbedding h)) h = fld (lw p.1, lw p.2.1, p.2.2) f (blockOneEmbedding h) := by
  simp only [fld, lie, MonoidHom.id_apply]
  congr 1
  funext t
  rw [map_mul, lowerBlock_exp_single_unit]

end GeneralLinearForms.Proofs₂.LowerBlockRestriction
