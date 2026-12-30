import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.LongWeylElement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula (gm_val StrictUpperIndexPair₂ sgF indexSuccEquiv glue glue_s up_cc up_cl up_lc upper_left_embedding_last_last mp_glue bijective_strictUpperIndexPair_succ)

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem sup_glue (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) :
    sup 0 (nN (glue u b)) = sup 0 (nN u) + ∑ i : Fin m, if i.val + 1 = m then b i else 0 := by
  unfold sup
  simp only [nN_val, of_apply, Nat.zero_le, true_and]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, M_cc, M_cl, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_add_distrib]
  have : ∀ k : Fin m, ¬ (m + 1 = k.val) := fun k => by have := k.2; omega
  simp [this]

theorem sup_zero : sup 0 (nN (0 : StrictUpperIndexPair₂ m → 𝕜)) = 0 := by
  unfold sup
  simp only [nN_val, of_apply, M_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h1 h2
  · exfalso; rw [h2] at h1; omega
  · rfl
  · rfl

theorem sup_id (u : StrictUpperIndexPair₂ m → 𝕜) (x : Fin m → 𝕜) :
    sup 0 (nN (glue u ((nN u).val.mulVec x))) = sup 0 (nN u) + sup 0 (uc x) := by
  rw [columnUnipotent_eq_upperUnipotent_glue_zero, sup_glue, sup_glue, sup_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [nN_val, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [unipotentMatrix_apply_self]
    · intro k _ hk
      have h1 : ¬ i < k := by intro hlt; have := k.2; have : i.val < k.val := hlt; omega
      simp [nM, Ne.symm hk, h1]
    · simp
  · rfl

theorem continuous_unipotentMatrix₄ : Continuous fun u : StrictUpperIndexPair₂ n → 𝕜 => (of (nM u) : Matrix (Fin n) (Fin n) 𝕜) := by
  refine continuous_matrix fun a b => ?_
  simp only [of_apply, nM]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem inv_val (u : StrictUpperIndexPair₂ n → 𝕜) : (nN u)⁻¹.val = (of (nM u)).adjugate := by
  rw [Matrix.coe_units_inv, nN_val, Matrix.inv_def, det_unipotentMatrix]; simp

def pL (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : StrictUpperIndexPair₂ m → 𝕜 := fun p => y (sgF (Sum.inl p))
def pR (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : Fin m → 𝕜 := fun j => y (sgF (Sum.inr j))

theorem glue_p (y : StrictUpperIndexPair₂ (m + 1) → 𝕜) : glue (pL y) (pR y) = y := by
  funext p
  obtain ⟨s, rfl⟩ := bijective_strictUpperIndexPair_succ.2 p
  rw [glue_s]; cases s <;> rfl
theorem pL_glue_eq (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : pL (glue u b) = u := funext fun p => glue_s u b (Sum.inl p)
theorem pR_glue_eq (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : pR (glue u b) = b := funext fun p => glue_s u b (Sum.inr p)

theorem glue_cont : Continuous fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2 := by
  refine continuous_pi fun q => ?_
  obtain ⟨s, rfl⟩ := bijective_strictUpperIndexPair_succ.2 q
  simp only [glue_s]
  cases s with
  | inl a => exact (continuous_apply a).comp continuous_fst
  | inr a => exact (continuous_apply a).comp continuous_snd

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def ee (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (m : ℕ) : (StrictUpperIndexPair₂ (m + 1) → 𝕜) ≃ᵐ (Fin m → 𝕜) × (StrictUpperIndexPair₂ m → 𝕜) where
  toFun := fun y => ((nN (pL y))⁻¹.val.mulVec (pR y), pL y)
  invFun := fun p => glue p.2 ((nN p.2).val.mulVec p.1)
  left_inv := fun y => by
    simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, glue_p]
  right_inv := fun p => by
    simp only [pL_glue_eq, pR_glue_eq, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  measurable_toFun := by
    have hL : Continuous (pL : (StrictUpperIndexPair₂ (m + 1) → 𝕜) → _) := continuous_pi fun p => continuous_apply _
    have hR : Continuous (pR : (StrictUpperIndexPair₂ (m + 1) → 𝕜) → _) := continuous_pi fun p => continuous_apply _
    refine Continuous.measurable ?_
    simp only [inv_val]
    exact ((continuous_unipotentMatrix₄.comp hL).matrix_adjugate.matrix_mulVec hR).prodMk hL
  measurable_invFun := by
    refine Continuous.measurable ?_
    simp only [nN_val]
    exact glue_cont.comp (continuous_snd.prodMk ((continuous_unipotentMatrix₄.comp continuous_snd).matrix_mulVec continuous_fst))

theorem main : HaarMeasureImageUnderLinearMap → St_Ndp := by
  intro lv 𝕜 _ _ _ μ m hμ
  refine ⟨ee 𝕜 m, ?_, fun y => ?_⟩
  · refine MeasurePreserving.symm (ee 𝕜 m).symm ?_
    have h1 : MeasurePreserving (fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => (id p.1, (nN p.1).val.mulVec p.2))
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
      refine MeasurePreserving.skew_product (g := fun (u : StrictUpperIndexPair₂ m → 𝕜) (x : Fin m → 𝕜) => (nN u).val.mulVec x) (MeasurePreserving.id (Measure.pi fun _ : StrictUpperIndexPair₂ m => μ)) ?_ (Eventually.of_forall fun u => ?_)
      · refine Continuous.measurable ?_
        simp only [nN_val, Function.uncurry]
        exact (continuous_unipotentMatrix₄.comp continuous_fst).matrix_mulVec continuous_snd
      · rw [lv 𝕜 μ m hμ (nN u), nN_det]; simp [md]
    have h2 : MeasurePreserving (Prod.swap : (Fin m → 𝕜) × (StrictUpperIndexPair₂ m → 𝕜) → (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜))
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
      Measure.measurePreserving_swap
    exact ((mp_glue μ).comp h1).comp h2
  · have hy : y = glue (pL y) ((nN (pL y)).val.mulVec ((nN (pL y))⁻¹.val.mulVec (pR y))) := by
      simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, glue_p]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hy]
      exact longWeyl_succ_mul_upperUnipotent_glue _ _
    · conv_lhs => rw [hy]
      exact sup_id _ _

end GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
