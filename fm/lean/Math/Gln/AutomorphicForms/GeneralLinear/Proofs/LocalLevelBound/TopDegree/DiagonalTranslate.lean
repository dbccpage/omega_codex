import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.TopDegree.IntegralAsSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelTopDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalGaussSumMatrix GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

def dd (t δ : v.adicCompletion k) (b : Fin (m + 1)) : v.adicCompletion k := if b = Fin.last m then δ / t else δ

theorem diagonalTranslateEntry_ne_zero {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) (b : Fin (m + 1)) : dd t δ b ≠ 0 := by
  unfold dd; split_ifs
  · exact div_ne_zero hδ ht
  · exact hδ

def DD {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) : GL (Fin (m + 1)) (v.adicCompletion k) := dg fun b => Units.mk0 (dd t δ b) (diagonalTranslateEntry_ne_zero ht hδ b)

theorem diagonalTranslate_val {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) : (DD (m := m) ht hδ).val = diagonal (dd t δ) := rfl

theorem det_DD {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) : (DD (m := m) ht hδ).val.det = δ ^ (m + 1) / t := by
  rw [diagonalTranslate_val, det_diagonal, Fin.prod_univ_castSucc]
  simp only [dd, (Fin.castSucc_lt_last _).ne, if_false, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ, mul_div_assoc]

theorem cutoff_phaseFunction_mul_diagonalTranslate (hb : St_bas) (hc : St_cmp) {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) (e : ℤ) (he : Valued.v (δ ^ (m + 1) / t) = WithZero.exp (-e))
    (y : GL (Fin (m + 1)) (v.adicCompletion k)) :
    restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖) (of.symm (y * DD ht hδ).val) = if y ∈ KO v (m + 1) then psi (ev v (δ / t * y.val (Fin.last m) (Fin.last m))) else 0 := by
  have e1 : ∀ a b, (of.symm (y * DD ht hδ).val) a b = y.val a b * dd t δ b := fun a b => by
    show (y.val * (DD ht hδ).val : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) a b = _
    rw [diagonalTranslate_val, mul_diagonal]
  have e2 : (of (of.symm (y * DD ht hδ).val)).det = y.val.det * (δ ^ (m + 1) / t) := by
    rw [Equiv.apply_symm_apply, Units.val_mul, det_mul, det_DD]
  have h1 : Valued.v (of (of.symm (y * DD ht hδ).val)).det = WithZero.exp (-e) ↔ Valued.v y.val.det = WithZero.exp (-(0 : ℤ)) := by
    rw [e2, map_mul, he, neg_zero, WithZero.exp_zero]
    exact mul_eq_right₀ WithZero.exp_ne_zero
  have h2 : (∀ a b, ‖(of.symm (y * DD ht hδ).val) a b‖ ≤ if b = Fin.last m then ‖δ‖ / ‖t‖ else ‖δ‖) ↔ ∀ a b, ‖y.val a b‖ ≤ 1 := by
    refine forall_congr' fun a => forall_congr' fun b => ?_
    have e3 : (if b = Fin.last m then ‖δ‖ / ‖t‖ else ‖δ‖) = ‖dd t δ b‖ := by
      unfold dd; split_ifs <;> simp
    rw [e1, e3, norm_mul]
    exact mul_le_iff_le_one_left (norm_pos_iff.2 (diagonalTranslateEntry_ne_zero ht hδ b))
  have e4 : (of.symm (y * DD ht hδ).val) (Fin.last m) (Fin.last m) = δ / t * y.val (Fin.last m) (Fin.last m) := by
    rw [e1, dd, if_pos rfl, mul_comm]
  simp only [restrictToDetValuation, TruncatedCornerCharacter, h1, h2, e4, mem_integralGL_iff_det_and_norm_le hb hc]
  by_cases g1 : Valued.v y.val.det = WithZero.exp (-(0 : ℤ))
  · by_cases g3 : ∀ a b, ‖y.val a b‖ ≤ 1
    · rw [if_pos g1, if_pos g3, if_pos ⟨g1, g3⟩]
    · rw [if_pos g1, if_neg g3, if_neg (fun h => g3 h.2)]
  · rw [if_neg g1, if_neg (fun h => g1 h.1)]

theorem integral_phase_diagonalTranslate_eq_zero (hB : ConverseTheoremPreliminaries.St_base) (lcF : GodementJacquet.AdicCompletionProperMeasure) (lcF2 : GodementJacquet.St_lcF2) (hlin : GodementJacquet.St_lin) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    {t δ : v.adicCompletion k} (ht : t ≠ 0) (hδ : δ ≠ 0) (e : ℤ) (he : Valued.v (δ ^ (m + 1) / t) = WithZero.exp (-e))
    {H : Type} [Group H] (j : GL (Fin (m + 1)) (v.adicCompletion k) →* H) (F : H → ℂ) (g : H) (h0 : LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖)) F g = 0) :
    ∫ x, ex0 (fun y => if y ∈ KO v (m + 1) then psi (ev v (δ / t * y.val (Fin.last m) (Fin.last m))) * F (g * j y * j (DD ht hδ)) else 0) x ∂muM μ (m + 1) (m + 1) = 0 := by
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have hL := ((hlin (v.adicCompletion k) μ _ _ (lcF2 k v μ inferInstance)).2 (m + 1) (m + 1)).2.2.2 (DD ht hδ)
  let T : Mx (m + 1) (v.adicCompletion k) ≃ₜ Mx (m + 1) (v.adicCompletion k) :=
    { toFun := fun x => of.symm (of x * (DD ht hδ).val)
      invFun := fun x => of.symm (of x * (DD ht hδ)⁻¹.val)
      left_inv := fun x => by
        show of.symm (of x * (DD ht hδ).val * (DD ht hδ)⁻¹.val) = x
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      right_inv := fun x => by
        show of.symm (of x * (DD ht hδ)⁻¹.val * (DD ht hδ).val) = x
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      continuous_toFun := by
        show Continuous fun x : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k) => x * (DD ht hδ).val
        exact continuous_id.matrix_mul continuous_const
      continuous_invFun := by
        show Continuous fun x : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k) => x * (DD ht hδ)⁻¹.val
        exact continuous_id.matrix_mul continuous_const }
  have h3 := T.measurableEmbedding.integral_map (μ := muM μ (m + 1) (m + 1)) (fun x => ex0 (fun y => F (g * j y)) x * restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖) x)
  have hL' : (muM μ (m + 1) (m + 1)).map T = _ := hL
  rw [hL', integral_smul_measure] at h3
  unfold LocalMatrixIntegral at h0
  rw [h0, smul_zero] at h3
  refine Eq.trans ?_ h3.symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ex0 (fun y => F (g * j y)) (of.symm (of x * (DD ht hδ).val)) * restrictToDetValuation e (TruncatedCornerCharacter v t ‖δ‖) (of.symm (of x * (DD ht hδ).val))
  rw [extendByZero_mul_fun, extendByZero_mul_right₂]
  congr 1
  funext y
  rw [cutoff_phaseFunction_mul_diagonalTranslate hB.bas hB.cmp ht hδ e he, map_mul, mul_assoc]
  split_ifs <;> ring

end GeneralLinearForms.Proofs₂.LocalLevelTopDegree
