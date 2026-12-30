import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.BlockMatrices

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem gauss_one_entry (r : ℝ) {R : ℕ} (a b : Fin R) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) ((1 : Matrix (Fin R) (Fin R) S.PS) a b) ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs
  · have := polyradiusGaussNorm_C (g := S.g) (C' := Cp) (fun _ => r) (1 : Cp)
    rw [map_one, norm_one] at this
    exact this.le
  · rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]; exact zero_le_one

theorem ds_one_matrix_entry {R : ℕ} (a b : Fin R) :
    Y.ds ((1 : Matrix (Fin R) (Fin R) S.PS) a b) = 0 := by
  rw [Matrix.one_apply]
  split_ifs
  · exact Derivation.map_one_eq_zero _
  · exact map_zero _

theorem twistedCocycleMatrix_mem_tateAlgebra (D : senModuleData S L Y) (hDs : leafDerivationBounded Y) {r : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) {σ : G} (hσ : σ ∈ D.H) (i j : Fin (D.R + D.R)) :
    twistedCocycleMatrix D σ i j ∈ tateAlgebraEqualRadius Cp S.g r := by
  obtain ⟨K, -, hK⟩ := hDs r hr
  have hU : ∀ a b, D.U σ a b ∈ tateAlgebraEqualRadius Cp S.g r := fun a b => mem_tateAlgebraEqualRadius_of_integralPowerSeries hr (D.U_int σ hσ a b)
  refine reindex_fromBlocks_entry_mem_subring _ _ _ _ _ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) hU i j
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (C_mem_tateAlgebraEqualRadius₇ r _) (hU a b)
  · exact (tateAlgebraEqualRadius Cp S.g r).zero_mem
  · rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact (tateAlgebraEqualRadius Cp S.g r).mul_mem (C_mem_tateAlgebraEqualRadius₇ r _) (hK _ (hU a b)).1

theorem norm_twistedCocycleMatrix_sub_one_le (D : senModuleData S L Y) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ f ∈ tateAlgebraEqualRadius Cp S.g r,
      Y.ds f ∈ tateAlgebraEqualRadius Cp S.g r ∧
        polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ds f) ≤ K * polyradiusGaussNorm (fun _ : Fin S.g => r) f)
    {σ : G} (hσ : σ ∈ D.H) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hU : ∀ a b, polyradiusGaussNorm (fun _ : Fin S.g => r)
      (D.U σ a b - (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b) ≤ η)
    (hc : ‖chiInvScalar S σ - 1‖ ≤ η) (i j : Fin (D.R + D.R)) :
    (twistedCocycleMatrix D σ - 1) i j ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) ((twistedCocycleMatrix D σ - 1) i j) ≤ 2 * (1 + K) * η := by
  have hr0 := (radii_pos' hr).1
  have hUm : ∀ a b, D.U σ a b ∈ tateAlgebraEqualRadius Cp S.g r := fun a b => mem_tateAlgebraEqualRadius_of_integralPowerSeries hr (D.U_int σ hσ a b)
  have hom : ∀ a b, (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b ∈ tateAlgebraEqualRadius Cp S.g r :=
    fun a b => one_matrix_entry_mem_subring _ a b
  have hcn : ‖chiInvScalar S σ‖ ≤ 2 := by
    have := norm_sub_norm_le (chiInvScalar S σ) 1
    rw [norm_one] at this
    linarith
  have hB : η ≤ 2 * (1 + K) * η := by nlinarith
  have hB2 : 2 * η ≤ 2 * (1 + K) * η := by nlinarith
  have hB3 : 2 * (K * η) ≤ 2 * (1 + K) * η := by nlinarith
  have hBn : 0 ≤ 2 * (1 + K) * η := by positivity
  have hone : (1 : Matrix (Fin (D.R + D.R)) (Fin (D.R + D.R)) S.PS) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv 1 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [Matrix.sub_apply, hone, twistedCocycleMatrix, senBlockCocycleMatrix, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  set c := chiInvScalar S σ
  have hCc : (MvPowerSeries.C c : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r := C_mem_tateAlgebraEqualRadius₇ r c
  rcases x with a | a <;> rcases y with b | b
  ·
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Sum.inl.injEq]
    have hsplit : MvPowerSeries.C c * D.U σ a b - (if a = b then (1 : S.PS) else 0) =
        MvPowerSeries.C c * (D.U σ a b - (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b) +
          MvPowerSeries.C (c - 1) * (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b := by
      rw [Matrix.one_apply, map_sub, map_one]; ring
    rw [hsplit]
    have h1m : MvPowerSeries.C c * (D.U σ a b - (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b) ∈
        tateAlgebraEqualRadius Cp S.g r := (tateAlgebraEqualRadius Cp S.g r).mul_mem hCc ((tateAlgebraEqualRadius Cp S.g r).sub_mem (hUm a b) (hom a b))
    have h2m : MvPowerSeries.C (c - 1) * (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b ∈
        tateAlgebraEqualRadius Cp S.g r := (tateAlgebraEqualRadius Cp S.g r).mul_mem (C_mem_tateAlgebraEqualRadius₇ r _) (hom a b)
    refine ⟨(tateAlgebraEqualRadius Cp S.g r).add_mem h1m h2m, ?_⟩
    refine (polyradiusGaussNorm_add_le_max (fun _ => hr0) h1m h2m).trans (max_le ?_ ?_)
    · rw [polyradiusGaussNorm_mul (fun _ => hr0) hCc ((tateAlgebraEqualRadius Cp S.g r).sub_mem (hUm a b) (hom a b)),
        polyradiusGaussNorm_C]
      calc ‖c‖ * _ ≤ 2 * η := mul_le_mul hcn (hU a b) (polyradiusGaussNorm_nonneg _ _) (by norm_num)
        _ ≤ _ := hB2
    · rw [polyradiusGaussNorm_mul (fun _ => hr0) (C_mem_tateAlgebraEqualRadius₇ r _) (hom a b), polyradiusGaussNorm_C]
      calc ‖c - 1‖ * _ ≤ η * 1 :=
            mul_le_mul hc (gauss_one_entry r a b) (polyradiusGaussNorm_nonneg _ _) hη0
        _ ≤ _ := by linarith
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.one_apply, reduceCtorEq,
      if_false, sub_zero]
    refine ⟨(tateAlgebraEqualRadius Cp S.g r).zero_mem, ?_⟩
    rw [polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact hBn
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply, reduceCtorEq, if_false, sub_zero]
    have hds : Y.ds (D.U σ a b) = Y.ds (D.U σ a b - (1 : Matrix (Fin D.R) (Fin D.R) S.PS) a b) := by
      rw [map_sub, ds_one_matrix_entry, sub_zero]
    have hdm := hK _ ((tateAlgebraEqualRadius Cp S.g r).sub_mem (hUm a b) (hom a b))
    rw [hds]
    refine ⟨(tateAlgebraEqualRadius Cp S.g r).mul_mem hCc hdm.1, ?_⟩
    rw [polyradiusGaussNorm_mul (fun _ => hr0) hCc hdm.1, polyradiusGaussNorm_C]
    calc ‖c‖ * _ ≤ 2 * (K * η) :=
          mul_le_mul hcn (hdm.2.trans (mul_le_mul_of_nonneg_left (hU a b) hK0))
            (polyradiusGaussNorm_nonneg _ _) (by norm_num)
      _ ≤ _ := hB3
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq]
    have := hU a b
    rw [Matrix.one_apply] at this
    exact ⟨(tateAlgebraEqualRadius Cp S.g r).sub_mem (hUm a b) (by split_ifs <;> simp),
      this.trans hB⟩

end

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
