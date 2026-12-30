import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.LowerBoundContinuity
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → ExtensionEmbeddingPropertiesHold → TranslateMeanProperties → St_fLow := by
  intro _ _ hcmp hm hco _ hext _ k k' _ _ _ _ _ _ _ m n X h η S₁ A M₁ φ V ε v t t' hs
  obtain ⟨L, -, hL⟩ := (hco k' n X.c).clm 0
  have hm0 : 0 < m := hs.pos
  set f : GL (Fin m) (EE k) → ℂ := fun g => co X.c 0 (v (lastRow₄ g)) (dg t' * X.j h (jE g)) with hf_def
  have hfc : Continuous f := by
    have e : f = fun g => (L (v (lastRow₄ g))) (dg t' * X.j h (jE g)) := by funext g; simp only [hf_def, hL]
    rw [e]
    have hl : Continuous (fun g : GL (Fin m) (EE k) => lastRow₄ g) := by
      simp_rw [lastRow_eq_row_pred hm0]
      exact continuous_pi fun i => Units.continuous_val.matrix_elem _ i
    exact continuous_eval.comp
      ((L.continuous.comp (hs.ki.diff.continuous.comp hl)).prodMk
        (continuous_const.mul ((hext k k' X.toExt m n h).cont.comp (hcmp k m).cont.2.1)))
  obtain ⟨ε', hε', hlow⟩ := low_of_cont f hfc.continuousAt
  refine ⟨ε', hε', fun D D' S r M e l T P hS σ hσ => ?_⟩
  have hpt' : ∀ i, pinf (t' i).val = 1 := fun i => (hS.base i).1
  have hpt : ∀ i, pinf (t i).val = 1 := fun i =>
    pinf_eq_one_of_pinf_iota_eq_one X.toExt _ (by rw [← hpt' (Fin.castLE h i), hs.ht i]; rfl)
  have hgt : glInfiniteComponent (dg t : G k m) = 1 := map_diagonalGL_eq_one hm pinf t hpt
  have hgt' : glInfiniteComponent (dg t' : G k' n) = 1 := map_diagonalGL_eq_one hm pinf t' hpt'
  have hW : co X.c 0 φ (dg t') = f 1 := by
    simp only [hf_def, map_one, mul_one]
    exact (hs.ki.one _ hgt').symm
  rw [hW]
  refine le_trans (hlow (glInfiniteComponent σ) hσ.1) (le_of_eq (congrArg norm ?_))
  obtain ⟨s, hs_def⟩ : ∃ s, s = glInfiniteComponent σ := ⟨_, rfl⟩
  obtain ⟨σf, hσf_def⟩ : ∃ σf, σf = (jE s)⁻¹ * σ := ⟨_, rfl⟩
  have hσ_eq : σ = jE s * σf := by rw [hσf_def, mul_inv_cancel_left]
  have hJ := (hcmp k m).jE s
  have hσf : Near (S : Set (Pl k)) 0 (M ^ e) σf := by
    refine ⟨?_, fun u hu => ?_, fun u => ?_⟩
    · rw [hσf_def, map_mul, map_inv, hJ.1, hs_def, inv_mul_cancel, Units.val_one, sub_self, norm_zero]
    · rw [hσf_def, map_mul, map_inv, hJ.2 u, inv_one, one_mul]; exact hσ.2.1 u hu
    · rw [hσf_def, map_mul, map_inv, hJ.2 u, inv_one, one_mul]; exact hσ.2.2 u
  have hP : P (lastRow₄ (dg t * σ)) := by
    rcases hS.cs with ⟨-, -, hPe, hlast⟩ | ⟨-, -, hPe⟩
    · subst hPe
      have h1 : lastRow₄ (dg t : G k m) = lastRow₄ (1 : G k m) := by
        rw [lastRow_eq_row_pred hm0, lastRow_eq_row_pred hm0]
        funext j
        have := hlast ⟨m - 1, by omega⟩ (by simp; omega)
        simp [dg, diagonal_apply, one_apply, this]
      have h2 : lastRow₄ (dg t * σ) = lastRow₄ σ := by
        rw [(hm (Ad k) m).lrow, h1, ← (hm (Ad k) m).lrow, one_mul]
      rw [h2]
      intro i u
      rw [lastRow_eq_row_pred hm0, lastRow_eq_row_pred hm0, map_mul, norm_mul]
      have hb := (hσ.2.2 u).2 ⟨m - 1, by omega⟩ i
      have key : ‖pv u (σ.val ⟨m - 1, by omega⟩ i - (1 : G k m).val ⟨m - 1, by omega⟩ i)‖ =
          ‖((gv u σ).val - 1) ⟨m - 1, by omega⟩ i‖ := by
        congr 1
        simp only [gv, Matrix.sub_apply, map_sub, Units.val_one]
        by_cases hri : (⟨m - 1, by omega⟩ : Fin m) = i
        · subst hri; simp
        · simp [one_apply_ne hri]
      rw [key]
      have h3 : ‖pv u ((M ^ e)⁻¹).val‖ * ‖pv u (M ^ e).val‖ = 1 := by
        rw [← norm_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, norm_one]
      calc _ ≤ ‖pv u ((M ^ e)⁻¹).val‖ * ‖pv u (M ^ e).val‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = 1 := h3
    · subst hPe; trivial
  unfold cutoffFirstFactor
  rw [if_pos hP]
  have hrow : pinf ∘ lastRow₄ (dg t * σ) = lastRow₄ s := by
    rw [← (((hm (Ad k) m).map (EE k) pinf).2.2.2 (dg t * σ)).1, hs_def]
    show lastRow₄ (glInfiniteComponent (dg t * σ)) = lastRow₄ (glInfiniteComponent σ)
    rw [map_mul, hgt, one_mul]
  have hc : X.j h (jE s * σf) * tau m t' = tau m t' * X.j h (jE s * σf) :=
    upperBlock_mul_diagonalGL_comm hm h (GeneralLinearGroup.map X.ι (jE s * σf)) _ fun i hi => if_pos hi
  have hel : X.j h (dg t * σ) * tau m t' = dg t' * X.j h (jE s) * X.j h σf := by
    rw [hσ_eq]
    calc X.j h (dg t * (jE s * σf)) * tau m t' = X.j h (dg t) * tau m t' * X.j h (jE s * σf) := by
          rw [map_mul, mul_assoc, hc, ← mul_assoc]
      _ = dg t' * X.j h (jE s) * X.j h σf := by rw [extensionEmbedding_diagonal_mul_eq_diagonal hm X.toExt h t t' hs.ht, map_mul, mul_assoc]
  rw [hrow, hel]
  have hV : v (lastRow₄ s) ∈ V := (hs.ki.mem _).1
  have hIn := (hs.mem _).1 hV
  have hK := hS.kf.2 (v (lastRow₄ s)) hIn.1.1.1 (lev_mono hext X.toExt _ M M₁ hS.compatibleData.le _ hIn.2)
  rw [co_lev hco X.c _ _ _ hK.1 _ _ ((hext k k' X.toExt m n h).near _ 0 (M ^ e) σf hσf),
    hK.2.1 _ (off_diagonalGL_mul_extensionEmbedding hm hcmp hext X.toExt h _ t' (fun i w hw => (hS.base i).2.1 w hw) s), hs_def]

end GeneralLinearForms.Proofs₂.TestFunctionLowerBound
