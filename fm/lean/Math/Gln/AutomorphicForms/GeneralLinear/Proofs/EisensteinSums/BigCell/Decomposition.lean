import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.BlockCriterion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellDecomposition₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinSectionContinuity (mC cell_iff)

theorem main : St_cell := by
  intro K _ i l γ
  obtain ⟨c, hc⟩ : ∃ c : Fin (i + l) → (Fin l → K), ∀ j r, c j r = γ.val (finSumFinEquiv (Sum.inr r)) j := ⟨_, fun _ _ => rfl⟩
  have htop : Submodule.span K (Set.range c) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have e : y = ∑ j, (∑ r, y r * γ⁻¹.val j (finSumFinEquiv (Sum.inr r))) • c j := by
      funext r'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ r : Fin l, ∑ j, y r * γ⁻¹.val j (finSumFinEquiv (Sum.inr r)) * γ.val (finSumFinEquiv (Sum.inr r')) j = y r * (if r' = r then 1 else 0) := by
        intro r
        have h2 : (γ.val * γ⁻¹.val) (finSumFinEquiv (Sum.inr r')) (finSumFinEquiv (Sum.inr r)) = if r' = r then 1 else 0 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]; simp
        rw [← h2, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [h1]; simp
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfr : Module.finrank K (Submodule.span K (Set.range c)) = l := by rw [htop, finrank_top, Module.finrank_fin_fun]
  obtain ⟨f, hf1, _, hf3⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range c)
  have li : LinearIndependent K (f ∘ finCongr hfr.symm) := hf3.comp _ (finCongr hfr.symm).injective
  choose φ hφ using fun t : Fin l => hf1 (finCongr hfr.symm t)
  have iφ : Function.Injective φ := by
    intro s t h
    apply li.injective
    show f (finCongr hfr.symm s) = f (finCongr hfr.symm t)
    rw [← hφ s, ← hφ t, h]
  have il : Function.Injective (eC i l ∘ Sum.inl) := (eC i l).injective.comp Sum.inl_injective
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (i + l)), ∀ t, σ (eC i l (Sum.inl t)) = φ t := by
    refine ⟨((Equiv.ofInjective _ il).symm.trans (Equiv.ofInjective φ iφ)).extendSubtype, fun t => ?_⟩
    have hmem : eC i l (Sum.inl t) ∈ Set.range (eC i l ∘ Sum.inl) := ⟨t, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem ((Equiv.ofInjective _ il).symm.trans (Equiv.ofInjective φ iφ)) (eC i l (Sum.inl t)) hmem]
    have : (Equiv.ofInjective _ il).symm ⟨eC i l (Sum.inl t), ⟨t, rfl⟩⟩ = t := Equiv.ofInjective_symm_apply il t
    simp only [Equiv.trans_apply, this]; rfl
  have hm : mC (γ * (pm σ)⁻¹).val = of fun r t => c (φ t) r := by
    ext r t
    have e1 : ((pm σ : GL (Fin (i + l)) K)⁻¹).val = (1 : Matrix _ _ K).submatrix (Equiv.refl _) σ := rfl
    simp only [mC, submatrix_apply, Function.comp, Units.val_mul, e1, Matrix.mul_apply, of_apply, hc, Matrix.one_apply, Equiv.refl_apply]
    rw [Finset.sum_eq_single (σ (eC i l (Sum.inl t)))]
    · simp [hσ]
    · intro b _ hb; simp [hb]
    · simp
  have hu : IsUnit (mC (γ * (pm σ)⁻¹).val) := by
    rw [hm, ← Matrix.linearIndependent_cols_iff_isUnit]
    have : (of fun r t => c (φ t) r : Matrix (Fin l) (Fin l) K).col = f ∘ finCongr hfr.symm := by
      funext t; exact hφ t
    rw [this]; exact li
  obtain ⟨u, a, d, ξ, e⟩ := (cell_iff _).2 hu
  exact ⟨u, a, d, ξ, σ, by rw [← e]; group⟩

end GeneralLinearForms.Proofs₂.BigCellDecomposition₃
