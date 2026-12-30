import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.AutomorphicVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.LowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.TestFunctionLowerBound GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → ForcedZeros.St_gLow := by
  intro _ _ hcmp hm hco _ hext _ k _ _ _ m n d c hd hcc
  obtain ⟨L, -, hL⟩ := (hco k n d.X.c).clm 0
  have hm0 : 0 < m := hd.pos
  set f : GL (Fin m) (EE k) → ℂ := fun g => co d.X.c 0 (c.vv (lastRow₄ g)) (dg d.t' * d.X.j d.h (jE g)) with hf_def
  have hfc : Continuous f := by
    have e : f = fun g => (L (c.vv (lastRow₄ g))) (dg d.t' * d.X.j d.h (jE g)) := by funext g; simp only [hf_def, hL]
    rw [e]
    have hl : Continuous (fun g : GL (Fin m) (EE k) => lastRow₄ g) := by
      simp_rw [lastRow_eq_row_pred hm0]
      exact continuous_pi fun i => Units.continuous_val.matrix_elem _ i
    exact continuous_eval.comp
      ((L.continuous.comp (hcc.ki.diff.continuous.comp hl)).prodMk
        (continuous_const.mul ((hext k k d.X.toExt m n d.h).cont.comp (hcmp k m).cont.2.1)))
  obtain ⟨ε', hε', hlow⟩ := low_of_cont f hfc.continuousAt
  refine ⟨ε', hε', fun σ hσ => ?_⟩
  have hbase := base_placesOver hd
  have hpt' : ∀ i, pinf (d.t' i).val = 1 := fun i => (hbase i).1
  have hpt : ∀ i, pinf (d.t i).val = 1 := fun i => hpt' _
  have hgt : glInfiniteComponent (dg d.t : G k m) = 1 := map_diagonalGL_eq_one hm pinf d.t hpt
  have hgt' : glInfiniteComponent (dg d.t' : G k n) = 1 := map_diagonalGL_eq_one hm pinf d.t' hpt'
  have hW : co d.X.c 0 d.φ (dg d.t') = f 1 := by
    simp only [hf_def, map_one, mul_one]
    exact (hcc.ki.one _ hgt').symm
  rw [← hd.c1, hW]
  refine le_trans (hlow (glInfiniteComponent σ) hσ.1) (le_of_eq (congrArg norm ?_))
  obtain ⟨s, hs_def⟩ : ∃ s, s = glInfiniteComponent σ := ⟨_, rfl⟩
  obtain ⟨σf, hσf_def⟩ : ∃ σf, σf = (jE s)⁻¹ * σ := ⟨_, rfl⟩
  have hσ_eq : σ = jE s * σf := by rw [hσf_def, mul_inv_cancel_left]
  have hJ := (hcmp k m).jE s
  have hσf : Near (d.S : Set (Pl k)) 0 (c.M ^ c.e) σf := by
    refine ⟨?_, fun u hu => ?_, fun u => ?_⟩
    · rw [hσf_def, map_mul, map_inv, hJ.1, hs_def, inv_mul_cancel, Units.val_one, sub_self, norm_zero]
    · rw [hσf_def, map_mul, map_inv, hJ.2 u, inv_one, one_mul]; exact hσ.2.1 u hu
    · rw [hσf_def, map_mul, map_inv, hJ.2 u, inv_one, one_mul]; exact hσ.2.2 u
  have hP : c.P (lastRow₄ (dg d.t * σ)) := by
    rcases hcc.cs with ⟨-, -, hPe, hlast⟩ | ⟨-, -, hPe⟩
    · rw [hPe]
      have h1 : lastRow₄ (dg d.t : G k m) = lastRow₄ (1 : G k m) := by
        rw [lastRow_eq_row_pred hm0, lastRow_eq_row_pred hm0]
        funext j
        have := hlast ⟨m - 1, by omega⟩ (by simp; omega)
        simp [dg, diagonal_apply, one_apply, this]
      have h2 : lastRow₄ (dg d.t * σ) = lastRow₄ σ := by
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
      by_cases huv : u = d.v
      · have : gv u σ = 1 := hσ.2.1 u (by rw [huv]; exact fun h => hd.nv h)
        rw [this]; simp
      · have h3 : ‖pv u ((c.M ^ c.e * d.Mv)⁻¹).val‖ * ‖pv u (c.M ^ c.e).val‖ = 1 := by
          have h4 : ‖pv u d.Mv.val‖ = 1 := hd.mdv.2.2 u huv
          have h5 : ‖pv u ((c.M ^ c.e * d.Mv)⁻¹).val‖ * ‖pv u (c.M ^ c.e * d.Mv).val‖ = 1 := by
            rw [← norm_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, norm_one]
          rwa [Units.val_mul (c.M ^ c.e), map_mul, norm_mul, h4, mul_one] at h5
        calc _ ≤ ‖pv u ((c.M ^ c.e * d.Mv)⁻¹).val‖ * ‖pv u (c.M ^ c.e).val‖ := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = 1 := h3
    · rw [hPe]; trivial
  show f (glInfiniteComponent σ) = cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 (dg d.t * σ)
  unfold cutoffFirstFactor
  rw [if_pos hP]
  have hrow : pinf ∘ lastRow₄ (dg d.t * σ) = lastRow₄ s := by
    rw [← (((hm (Ad k) m).map (EE k) pinf).2.2.2 (dg d.t * σ)).1, hs_def]
    show lastRow₄ (glInfiniteComponent (dg d.t * σ)) = lastRow₄ (glInfiniteComponent σ)
    rw [map_mul, hgt, one_mul]
  have hc : d.X.j d.h (jE s * σf) * tau m d.t' = tau m d.t' * d.X.j d.h (jE s * σf) :=
    upperBlock_mul_diagonalGL_comm hm d.h (GeneralLinearGroup.map d.X.ι (jE s * σf)) _ fun i hi => if_pos hi
  have hel : d.X.j d.h (dg d.t * σ) * tau m d.t' = dg d.t' * d.X.j d.h (jE s) * d.X.j d.h σf := by
    rw [hσ_eq]
    calc d.X.j d.h (dg d.t * (jE s * σf)) * tau m d.t' = d.X.j d.h (dg d.t) * tau m d.t' * d.X.j d.h (jE s * σf) := by
          rw [map_mul, mul_assoc, hc, ← mul_assoc]
      _ = dg d.t' * d.X.j d.h (jE s) * d.X.j d.h σf := by rw [extensionEmbedding_diagonal_mul_eq_diagonal hm d.X.toExt d.h d.t d.t' (ht hd), map_mul, mul_assoc]
  rw [hrow, hel]
  have hVm : c.vv (lastRow₄ s) ∈ d.V := (hcc.ki.mem _).1
  have hK := hcc.kf.2 (c.vv (lastRow₄ s)) (hV hd hcc _ hVm).1 (hV hd hcc _ hVm).2
  rw [co_lev hco d.X.c _ _ _ hK.1 _ _ ((hext k k d.X.toExt m n d.h).near _ 0 (c.M ^ c.e) σf hσf),
    hK.2.1 _ (off_diagonalGL_mul_extensionEmbedding hm hcmp hext d.X.toExt d.h _ d.t' (fun i w hw => (hbase i).2.1 w (by
      rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas] at hw ⊢; exact places_subset_enlarged_places hw)) s), hs_def]

end GeneralLinearForms.Proofs₂.GlobalIntegralLowerRank
