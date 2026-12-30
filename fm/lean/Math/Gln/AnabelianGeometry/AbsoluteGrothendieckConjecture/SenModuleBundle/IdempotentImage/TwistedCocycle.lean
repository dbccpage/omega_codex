import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.CoordinateAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LocalNormalForm.Identities

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem chiInvScalar_one (S : W4Base p Cp G) : chiInvScalar S (1 : G) = 1 := by
  simp [chiInvScalar]

theorem chiInv_mul (S : W4Base p Cp G) (σ τ : G) :
    chiInvScalar S (σ * τ) = chiInvScalar S σ * chiInvScalar S τ := by
  simp only [chiInvScalar, map_mul, mul_inv_rev, Units.val_mul]
  ring

theorem chi_chiInv (S : W4Base p Cp G) (σ : G) :
    (C (S.ι (S.chi σ : ℤ_[p])) : S.PS) * C (chiInvScalar S σ) = 1 := by
  rw [chiInvScalar, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
    map_one]

theorem act_chiInv {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) (σ τ : G) :
    Y.act σ (C (chiInvScalar S τ)) = C (chiInvScalar S τ) := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_C, chiInvScalar, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix]

theorem ds_C_eq_zero {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) (x : Cp) :
    Y.ds (C x) = 0 := by
  rw [MvPowerSeries.c_eq_algebraMap]
  exact Y.ds.map_algebraMap x

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem twistedCocycleMatrix_one (D : senModuleData S L Y) : twistedCocycleMatrix D 1 = 1 := by
  have h2 : (1 : Matrix (Fin D.R) (Fin D.R) S.PS).map Y.ds = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp
  simp only [twistedCocycleMatrix, senBlockCocycleMatrix, chiInvScalar_one, map_one, D.U_one, one_smul, h2,
    Matrix.fromBlocks_one]
  rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem twistedCocycleMatrix_mul (D : senModuleData S L Y) {σ τ : G} (hσ : σ ∈ D.H) (hτ : τ ∈ D.H) :
    twistedCocycleMatrix D (σ * τ) = twistedCocycleMatrix D σ * (twistedCocycleMatrix D τ).map (Y.act σ) := by
  have hfix := act_chiInv Y σ τ
  have hm1 : ((C (chiInvScalar S τ) : S.PS) • D.U τ).map (Y.act σ) =
      (C (chiInvScalar S τ) : S.PS) • (D.U τ).map (Y.act σ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul, hfix]
  have hm2 : ((C (chiInvScalar S τ) : S.PS) • (D.U τ).map Y.ds).map (Y.act σ) =
      (C (chiInvScalar S τ) : S.PS) • ((C (chiInvScalar S σ) : S.PS) •
        ((D.U τ).map (Y.act σ)).map Y.ds) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_mul, hfix,
      Y.leafDeriv_equivariant]
    rfl
  have hm0 : (0 : Matrix (Fin D.R) (Fin D.R) S.PS).map (Y.act σ) = 0 := by
    exact Matrix.ext fun i j => map_zero (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom Y σ)
  have hc : (C (chiInvScalar S (σ * τ)) : S.PS) = C (chiInvScalar S σ) * C (chiInvScalar S τ) := by
    rw [chiInv_mul, map_mul]
  have hUm := D.U_mul σ hσ τ hτ
  have hL := AbsoluteGrothendieck.SenModuleBundle.Loc.matrixLeibnizRule_holds Cp S.PS Y.ds D.R D.R D.R (D.U σ) ((D.U τ).map (Y.act σ))
  unfold twistedCocycleMatrix senBlockCocycleMatrix
  rw [reindex_finSumFinEquiv_map, Matrix.fromBlocks_map, hm1, hm0, hm2, reindex_finSumFinEquiv_mul,
    Matrix.fromBlocks_multiply]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, hUm, Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · simp
  · rw [hc, hUm, hL]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    rw [mul_comm (C (chiInvScalar S τ) : S.PS)]
  · rw [hUm, Matrix.mul_zero, zero_add]

theorem twistedCocycleProperties_holds (D : senModuleData S L Y) : twistedCocycleProperties D := by
  intro Cm Cm' hmem hI hII
  have := isDomain_mvPowerSeries_fin (Cp := Cp) S.g
  have hs := leafFunctionData_sF_ne_zero Y
  refine ⟨twistedCocycleMatrix_one D, fun σ hσ τ hτ => twistedCocycleMatrix_mul D hσ hτ, fun r hr σ hσ w hw => ?_⟩
  let φ : S.PS →+* S.PS := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom Y σ).toRingHom
  have hac := chi_chiInv S σ
  have hdc := ds_C_eq_zero Y (chiInvScalar S σ)
  have hφs : φ Y.sF = C (S.ι (S.chi σ : ℤ_[p])) * Y.sF := actionScalesByCharacter_holds Y σ
  have hφd : ∀ f, φ (Y.ds f) = C (chiInvScalar S σ) * Y.ds (φ f) := fun f => Y.leafDeriv_equivariant σ f
  have hU : D.U σ * D.T.map φ = Y.sF • (D.U σ).map Y.ds + D.T * D.U σ := by
    have h := D.U_sen σ hσ
    exact h
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  refine ⟨⟨fun i => ?_, rho_img (⇑Y.ds) φ hs hac hφs hI hU hw.2⟩,
    twisted_action_senBlockConnection Y.ds φ hs Y.leafDeriv_leafCoord hac hdc hφs hφd hI hII hU hw.2⟩
  have hUr : ∀ a b, D.U σ a b ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun a b => AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mem_tateAlgebraEqualRadius_of_integralPowerSeries hr (D.U_int σ hσ a b)
  have hCr : (C (chiInvScalar S σ) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r := MvPowerSeries.isRestricted_C _ _
  refine mulVec_mem' _ (reindex_fromBlocks_entry_mem _ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) hUr)
    (fun j => (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 (hw.1 j)).1) i
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem hCr (hUr a b)
  · exact (tateAlgebraEqualRadius Cp S.g r).zero_mem
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem hCr (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) hr (hUr a b))

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
