import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.Invariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}
open GeneralLinearForms.Proofs₂.LocalZetaFiniteSum (cut_eq unit_of det_le inv_le)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (det_near nrm_one)

theorem pk (hb : St_bas) (hc : St_cmp) {t : v.adicCompletion k} {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ KO v (m + 1))
    (hr : ∀ b, κ.val (Fin.last m) b = if b = Fin.last m then 1 else 0) {x : Mx (m + 1) (v.adicCompletion k)} (hx : ‖x‖ ≤ 1 ∧ Row v t x) :
    ‖(of.symm (κ.val * of x) : Mx (m + 1) (v.adicCompletion k))‖ ≤ 1 ∧ Row v t (of.symm (κ.val * of x)) := by
  refine ⟨(norm_matrix_le_iff_entries _ _ zero_le_one).2 fun a b => ?_, fun b => ?_⟩
  · have := norm_mul_entry_le₃ (hb k) v κ.val (of x) zero_le_one zero_le_one (fun a b => (((hc k (m + 1)).ko v κ).1 hκ a b).1) ((norm_matrix_le_iff_entries _ _ zero_le_one).1 hx.1) a b
    rwa [mul_one] at this
  · have : (of.symm (κ.val * of x) : Mx (m + 1) (v.adicCompletion k)) (Fin.last m) b = x (Fin.last m) b := by
      show (κ.val * of x) (Fin.last m) b = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
      · rw [hr, if_pos rfl, one_mul]; rfl
      · intro a _ ha; rw [hr, if_neg ha, zero_mul]
      · simp
    rw [this]
    exact hx.2 b

theorem inv_row {R : Type} [CommRing R] {κ : GL (Fin (m + 1)) R} (hr : ∀ b, κ.val (Fin.last m) b = if b = Fin.last m then 1 else 0) (b : Fin (m + 1)) :
    κ⁻¹.val (Fin.last m) b = if b = Fin.last m then 1 else 0 := by
  have e : (κ.val * κ⁻¹.val) (Fin.last m) b = κ⁻¹.val (Fin.last m) b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
    · rw [hr, if_pos rfl, one_mul]
    · intro a _ ha; rw [hr, if_neg ha, zero_mul]
    · simp
  rw [← e, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply]
  simp only [eq_comm]

theorem cutD_IR_mul_left_eq (hb : St_bas) (hc : St_cmp) (t : v.adicCompletion k) (e : ℤ) {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ KO v (m + 1))
    (hr : ∀ b, κ.val (Fin.last m) b = if b = Fin.last m then 1 else 0) (x : Mx (m + 1) (v.adicCompletion k)) :
    restrictToDetValuation e (IR v t) (of.symm (κ.val * of x)) = restrictToDetValuation e (IR v t) x := by
  have e1 : Valued.v (of (of.symm (κ.val * of x) : Mx (m + 1) (v.adicCompletion k))).det = Valued.v (of x).det := by
    show Valued.v (κ.val * of x).det = _
    rw [Matrix.det_mul, map_mul, GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ hκ, one_mul]
  have e2 : IR v t (of.symm (κ.val * of x)) = IR v t x := by
    unfold IR
    refine if_congr ⟨fun h => ?_, pk hb hc hκ hr⟩ rfl rfl
    have := pk hb hc ((KO v (m + 1)).inv_mem hκ) (inv_row hr) h
    have e3 : (of.symm (κ⁻¹.val * of (of.symm (κ.val * of x) : Mx (m + 1) (v.adicCompletion k))) : Mx (m + 1) (v.adicCompletion k)) = x := by
      show of.symm (κ⁻¹.val * (κ.val * of x)) = x
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
    rwa [e3] at this
  unfold restrictToDetValuation
  rw [e1, e2]

theorem cut_neg (hb : St_bas) (t : v.adicCompletion k) {e : ℤ} (he : e < 0) : restrictToDetValuation e (IR (m := m) v t) = 0 := by
  funext x
  rw [cut_eq (hb k)]
  split_ifs with h
  · unfold IR
    rw [if_neg fun h' => ?_]; rfl
    have := det_le (A := of x) ((norm_matrix_le_iff_entries _ _ zero_le_one).1 h'.1)
    rw [h, one_pow] at this
    have : 1 < q v ^ (-e) := one_lt_zpow₀ (q_gt v) (by omega)
    linarith
  · rfl
