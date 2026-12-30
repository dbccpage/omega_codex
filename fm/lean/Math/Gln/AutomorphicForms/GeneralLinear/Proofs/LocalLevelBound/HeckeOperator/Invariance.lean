import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.Vanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.FiniteSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}
open GeneralLinearForms.Proofs₂.LocalZetaFiniteSum (small decomp Lam ginv cut_eq unit_of)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)

theorem fsum' (hb : St_bas) (hq : NumberFieldPlaces.St_q1) (hlc : GodementJacquet.AdicCompletionProperMeasure) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k) (e : ℤ) (t0 : t ≠ 0)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) : ∃ ν : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ y ∈ ν.support, ‖y.val.det‖ = q v ^ (-e) ∧ Ψ y.val ≠ 0) ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ), HasLevelAlong v j t Φ → ∀ g, LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ g = ν.sum fun y c => c * Φ (g * j y) := by
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have fm : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  obtain ⟨t', t0', ht', htt⟩ := small hb hq t t0
  obtain ⟨δ₀, R, hδ₀, hR, u1, u2⟩ := GeneralLinearForms.GodementJacquet.FinitePlaceLocalConstancy.uniform_local_constancy Ψ hΨ.1 hΨ.2
  have q0 : 0 < q v := by linarith [(hq k).1 v]
  have hρ : 0 < q v ^ (-e) := zpow_pos q0 _
  have c1 : 1 ≤ max R 1 := le_max_right _ _
  have cp : 0 < max R 1 ^ n := by positivity
  have tp : 0 < ‖t'‖ := norm_pos_iff.2 t0'
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ (q v ^ (-e))⁻¹ * max R 1 ^ n * δ ≤ ‖t'‖ := by
    refine ⟨min (δ₀ / 2) (‖t'‖ * q v ^ (-e) / max R 1 ^ n), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc (q v ^ (-e))⁻¹ * max R 1 ^ n * min (δ₀ / 2) (‖t'‖ * q v ^ (-e) / max R 1 ^ n) ≤ (q v ^ (-e))⁻¹ * max R 1 ^ n * (‖t'‖ * q v ^ (-e) / max R 1 ^ n) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ‖t'‖ := by field_simp
  have h1 : ∀ x w : Mx n (v.adicCompletion k), ‖w‖ ≤ δ → Ψ (x + w) = Ψ x := fun x w hw => u1 _ _ (by rw [add_sub_cancel_left]; exact hw.trans_lt d1)
  have h2 : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ max R 1 := fun x hx => (u2 x hx).trans (le_max_left _ _)
  obtain ⟨Q, c, hQ⟩ := decomp (muM μ n n) (Lam v n δ hδ.le) δ (max R 1) hδ (fun _ => Iff.rfl)
  refine ⟨∑ p ∈ Q.filter (fun p => ‖(of p.out).det‖ = q v ^ (-e) ∧ Ψ p.out ≠ 0), Finsupp.single (GeneralLinearForms.Proofs₂.LocalZetaFiniteSum.un p.out) (c p * Ψ p.out), fun y hy => ?_, fun H _ j Φ hΦ g => ?_⟩
  · obtain ⟨p, hp, hy'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    have := Finset.mem_singleton.1 (Finsupp.support_single_subset hy')
    have hd := (Finset.mem_filter.1 hp).2
    rw [this]
    unfold GeneralLinearForms.Proofs₂.LocalZetaFiniteSum.un
    rw [dif_pos (unit_of _ hρ hd.1)]
    exact hd
  · unfold LocalMatrixIntegral
    rw [hQ _ (fun x w hw => ginv (hb k) t t' t0' ht' htt e q0 Ψ _ δ c1 hδ.le d2 h1 h2 j Φ hΦ g x w hw) fun x hx => h2 x fun h0 => hx (by rw [cut_eq (hb k), h0]; simp)]
    rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cut_eq (hb k)]
    by_cases hd : ‖(of p.out).det‖ = q v ^ (-e)
    · by_cases h0 : Ψ p.out = 0
      · have hn : ¬(‖(of p.out).det‖ = q v ^ (-e) ∧ Ψ p.out ≠ 0) := fun h => h.2 h0
        rw [if_pos hd, if_neg hn, h0, mul_zero, mul_zero]
      · have hn : ‖(of p.out).det‖ = q v ^ (-e) ∧ Ψ p.out ≠ 0 := ⟨hd, h0⟩
        rw [if_pos hd, if_pos hn, Finsupp.sum_single_index (zero_mul _)]
        unfold ex0 GeneralLinearForms.Proofs₂.LocalZetaFiniteSum.un
        rw [dif_pos (unit_of _ hρ hd), dif_pos (unit_of _ hρ hd)]
        ring
    · have hn : ¬(‖(of p.out).det‖ = q v ^ (-e) ∧ Ψ p.out ≠ 0) := fun h => hd h.1
      rw [if_neg hd, if_neg hn, mul_zero, mul_zero]

theorem integralOperator_mul_integralGL (hbas : St_bas) (hlc2 : GodementJacquet.St_lcF2) (hlin : GodementJacquet.St_lin) (hlc : GodementJacquet.AdicCompletionProperMeasure) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {H : Type} [Group H]
    (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (κ : GL (Fin n) (v.adicCompletion k)) (hκ : κ ∈ KO v n)
    (hΨ : ∀ x, Ψ (of.symm (κ.val * of x)) = Ψ x) (g : H) : LocalMatrixIntegral μ j Ψ Φ (g * j κ) = LocalMatrixIntegral μ j Ψ Φ g := by
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hL := ((hlin (v.adicCompletion k) μ _ _ (hlc2 k v μ inferInstance)).2 n n).2.2.1 κ
  have hd : ‖κ.val.det‖ = 1 := by
    have := (((hbas k).nrm v κ.val.det).2.1 0).1 (by rw [GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ hκ]; simp)
    simpa using this
  rw [hd] at hL
  simp only [inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hL
  let T : Mx n (v.adicCompletion k) ≃ₜ Mx n (v.adicCompletion k) :=
    { toFun := fun x => of.symm (κ.val * of x)
      invFun := fun x => of.symm (κ⁻¹.val * of x)
      left_inv := fun x => by
        show of.symm (κ⁻¹.val * (κ.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      right_inv := fun x => by
        show of.symm (κ.val * (κ⁻¹.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      continuous_toFun := by
        show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion k) => κ.val * x
        exact continuous_const.matrix_mul continuous_id
      continuous_invFun := by
        show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion k) => κ⁻¹.val * x
        exact continuous_const.matrix_mul continuous_id }
  have hmp : MeasurePreserving T (muM μ n n) (muM μ n n) := ⟨T.continuous.measurable, hL⟩
  have := hmp.integral_comp T.measurableEmbedding (fun x => ex0 (fun y => Φ (g * j y)) x * Ψ x)
  unfold LocalMatrixIntegral
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ex0 (fun y => Φ (g * j y)) (of.symm (κ.val * of x)) * Ψ (of.symm (κ.val * of x))
  rw [GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂.extendZero_mul_left, hΨ x]
  simp only [map_mul, mul_assoc]
