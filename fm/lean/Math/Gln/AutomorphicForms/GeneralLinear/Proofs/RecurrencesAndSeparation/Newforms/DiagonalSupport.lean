import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.Weights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.NewformTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.NewformConstruction GeneralLinearForms.Proofs₂.ClassLocalFactorisation

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem diagonal_support_exponent (Bs : AdeleComponentProperties k) (Cn : AdelicGLComponentProperties k n) (C : AdelicGLComponentProperties k (n + 1)) (hmat : ReductionTheory.St_mat) (iwa : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hn : 0 < n)
    {l : Fin n → ℤ} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) {B ηv : GL (Fin (n + 1)) (v.adicCompletion k)} (hB : IsUnipotentFromRow 1 B) (hη : ηv ∈ KO v (n + 1))
    (h : up n.le_succ ((dg fun i => ϖ ^ l i) * κ) = B * ηv) :
    ∃ (e : ℤ) (T : (v.adicCompletion k)ˣ) (u : GL (Fin (n + 1)) (v.adicCompletion k)), T.val = B.val 0 0 ∧ Valued.v T.val = WithZero.exp (-e) ∧ l = le0 n e ∧ Uni u ∧ B = u * blockScalarDiagonal 1 T ∧ (0 ≤ e → ‖sup 0 u‖ ≤ 1) := by
  have MK := hmat (v.adicCompletion k) (n + 1)
  have hq := q_gt v
  obtain ⟨T, u, hT, hu, hBu, hen⟩ := q1_dec (Nat.succ_pos n) hB
  obtain ⟨e, he⟩ : ∃ e : ℤ, Valued.v T.val = WithZero.exp (-e) := ⟨-WithZero.log (Valued.v T.val), by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 T.ne_zero)]⟩
  have hw : Valued.v ((ϖ ^ e)⁻¹ * T).val = 1 := by
    rw [Units.val_mul, map_mul, he, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    simp
  have D1 : up n.le_succ ((dg fun i => ϖ ^ l i) * κ) = 1 * (dg fun i => ϖ ^ lp l i) * up n.le_succ κ := by rw [map_mul, up_dg_zpow_eq_dg_lp MK, one_mul]
  have eT : blockScalarDiagonal 1 T = (blockScalarDiagonal 1 (ϖ ^ e) : GL (Fin (n + 1)) (v.adicCompletion k)) * blockScalarDiagonal 1 ((ϖ ^ e)⁻¹ * T) := by rw [← blockScalar_mul, mul_inv_cancel_left]
  have D2 : up n.le_succ ((dg fun i => ϖ ^ l i) * κ) = u * (dg fun i => ϖ ^ le0 (n + 1) e i) * (blockScalarDiagonal 1 ((ϖ ^ e)⁻¹ * T) * ηv) := by
    rw [h, hBu, dg_zpow_le0_eq_dia_one, eT]; group
  have uq : lp l = le0 (n + 1) e := (iwa k v (n + 1) ϖ hϖ _).unique ⟨1, _, uni_one.1, blockEmbedding_integral_subgroup_lemma MK Cn C hκ, D1⟩ ⟨u, _, hu, mul_mem (blockScalar_mem_integralGL Bs C hw) hη, D2⟩
  refine ⟨e, T, u, hT, he, lp_le0 hn uq, hu, hBu, fun e0 => ?_⟩
  have eB : B = (dg fun i => ϖ ^ le0 (n + 1) e i) * (up n.le_succ κ * ηv⁻¹) := by
    have : B = up n.le_succ ((dg fun i => ϖ ^ l i) * κ) * ηv⁻¹ := by rw [h, mul_inv_cancel_right]
    rw [this, D1, uq]; group
  have kk : up n.le_succ κ * ηv⁻¹ ∈ KO v (n + 1) := mul_mem (blockEmbedding_integral_subgroup_lemma MK Cn C hκ) (inv_mem hη)
  have Bi : ∀ a c, ‖B.val a c‖ ≤ 1 := fun a c => by
    rw [eB]
    show ‖((Matrix.diagonal fun i => ((ϖ ^ le0 (n + 1) e i : (v.adicCompletion k)ˣ) : v.adicCompletion k)) * (up n.le_succ κ * ηv⁻¹).val) a c‖ ≤ 1
    rw [Matrix.diagonal_mul, norm_mul, norm_zpow_unif Bs hϖ]
    refine mul_le_one₀ ?_ (norm_nonneg _) ((C.ko v _).1 kk a c).1
    rw [← zpow_zero (q v)]
    refine zpow_le_zpow_right₀ hq.le ?_
    unfold le0
    split_ifs <;> omega
  unfold sup
  refine norm_sum_le_ultrametric Bs _ _ zero_le_one fun a _ => norm_sum_le_ultrametric Bs _ _ zero_le_one fun c _ => ?_
  split_ifs with hh
  · rw [hen a c (by omega)]; exact Bi a c
  · simp

end GeneralLinearForms.Proofs₂.NewformTheorem
