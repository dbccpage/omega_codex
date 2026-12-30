import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBoundsConcatenation
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCellSmoothness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellBlockDeterminant

variable {i l : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def bA (M : Mx (i + l) ℝ) : Matrix (Fin i) (Fin i) ℝ := of fun a b => M (Fin.castAdd l a) (Fin.castAdd l b)
def bB (M : Mx (i + l) ℝ) : Matrix (Fin i) (Fin l) ℝ := of fun a b => M (Fin.castAdd l a) (Fin.natAdd i b)
def bC (M : Mx (i + l) ℝ) : Matrix (Fin l) (Fin i) ℝ := of fun a b => M (Fin.natAdd i a) (Fin.castAdd l b)
def bD (M : Mx (i + l) ℝ) : Matrix (Fin l) (Fin l) ℝ := of fun a b => M (Fin.natAdd i a) (Fin.natAdd i b)
def invBlockDMulBlockC (M : Mx (i + l) ℝ) : Matrix (Fin l) (Fin i) ℝ := (bD M)⁻¹ * bC M
def sk (M : Mx (i + l) ℝ) : Matrix (Fin i) (Fin i) ℝ := bA M - bB M * invBlockDMulBlockC M

lemma blk (M : Mx (i + l) ℝ) : (of M : Matrix _ _ ℝ) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (bA M) (bB M) (bC M) (bD M)) := by
  ext a b
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;> simp [bA, bB, bC, bD]

lemma det_of (M : Mx (i + l) ℝ) (v : Matrix (Fin l) (Fin i) ℝ) (h : bC M = bD M * v) : (of M).det = (bA M - bB M * v).det * (bD M).det := by
  rw [blk M, det_reindex_self, h]
  have : fromBlocks (bA M) (bB M) (bD M * v) (bD M) = fromBlocks (bA M - bB M * v) (bB M) 0 (bD M) * fromBlocks 1 0 v 1 := by
    simp [fromBlocks_multiply]
  rw [this, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

lemma bC_eq_bD_mul_vk (M : Mx (i + l) ℝ) (h : (bD M).det ≠ 0) : bC M = bD M * invBlockDMulBlockC M := by
  unfold invBlockDMulBlockC
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]

lemma sk_det (M : Mx (i + l) ℝ) (hM : (of M).det ≠ 0) (h : (bD M).det ≠ 0) : (sk M).det ≠ 0 := by
  intro h0
  apply hM
  rw [det_of M _ (bC_eq_bD_mul_vk M h)]
  show (sk M).det * _ = 0
  rw [h0, zero_mul]

lemma contDiffAt_matrix_inv_apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (M : P → Matrix (Fin k) (Fin k) ℝ) (p₀ : P) (h : ∀ a b, ContDiffAt ℝ ω' (fun p => M p a b) p₀)
    (h0 : (M p₀).det ≠ 0) (a b : Fin k) : ContDiffAt ℝ ω' (fun p => (M p)⁻¹ a b) p₀ := by
  have e : (fun p => (M p)⁻¹ a b) = fun p => ((M p).det)⁻¹ * ((M p).updateRow b (Pi.single a 1)).det := by
    funext q
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [e]
  refine ((contDiffAt_det_of_entries M p₀ h).inv h0).mul ?_
  refine contDiffAt_det_of_entries _ p₀ fun r s => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hi : r = b
  · simp only [hi, if_true]; exact contDiffAt_const
  · simp only [hi, if_false]; exact h r s

lemma contDiffAt_matrix_mul_apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k₁ k₂ k₃ : ℕ} (M : P → Matrix (Fin k₁) (Fin k₂) ℝ) (N : P → Matrix (Fin k₂) (Fin k₃) ℝ) (p₀ : P)
    (h : ∀ a b, ContDiffAt ℝ ω' (fun p => M p a b) p₀) (h' : ∀ a b, ContDiffAt ℝ ω' (fun p => N p a b) p₀) (a : Fin k₁) (b : Fin k₃) :
    ContDiffAt ℝ ω' (fun p => (M p * N p) a b) p₀ := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun c _ => (h a c).mul (h' c b)

lemma contDiffAt_vk_apply (p : Mx (i + l) ℝ) (h : (bD p).det ≠ 0) (a : Fin l) (b : Fin i) : ContDiffAt ℝ ω' (fun q : Mx (i + l) ℝ => invBlockDMulBlockC q a b) p :=
  contDiffAt_matrix_mul_apply _ _ p (contDiffAt_matrix_inv_apply _ p (fun r s => (ent (i + l) _ _).contDiffAt) h) (fun r s => (ent (i + l) _ _).contDiffAt) a b

lemma contDiffAt_sk_apply (p : Mx (i + l) ℝ) (h : (bD p).det ≠ 0) (a b : Fin i) : ContDiffAt ℝ ω' (fun q : Mx (i + l) ℝ => sk q a b) p := by
  unfold sk
  simp only [Matrix.sub_apply]
  exact (ent (i + l) _ _).contDiffAt.sub (contDiffAt_matrix_mul_apply _ _ p (fun r s => (ent (i + l) _ _).contDiffAt) (contDiffAt_vk_apply p h) a b)

lemma contDiffAt_det_bD (p : Mx (i + l) ℝ) : ContDiffAt ℝ ω' (fun q : Mx (i + l) ℝ => (bD q).det) p :=
  contDiffAt_det_of_entries _ p fun a b => (ent (i + l) _ _).contDiffAt

lemma continuous_det_bottomRightBlock : Continuous fun q : Mx (i + l) ℝ => (bD q).det :=
  continuous_iff_continuousAt.mpr fun p => (contDiffAt_det_bD p).continuousAt

lemma closedS (K : Set (Fin l → Fin i → ℝ)) (hK : IsCompact K) : IsClosed {M : Mx (i + l) ℝ | ∃ v ∈ K, bC M = bD M * of v} := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {p : Mx (i + l) ℝ × K | (fun a b => p.1 (Fin.natAdd i a) (Fin.castAdd l b)) = fun (a : Fin l) (b : Fin i) => ∑ c : Fin l, p.1 (Fin.natAdd i a) (Fin.natAdd i c) * p.2.val c b} := by
    refine isClosed_eq (by fun_prop) ?_
    refine continuous_pi fun a => continuous_pi fun b => continuous_finset_sum _ fun c _ => Continuous.mul (by fun_prop) ?_
    exact (continuous_apply b).comp ((continuous_apply c).comp (continuous_subtype_val.comp continuous_snd))
  have := isClosedMap_fst_of_compactSpace _ hc
  convert this using 1
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Subtype.exists]
  constructor
  · rintro ⟨v, hv, e⟩
    refine ⟨v, hv, ?_⟩
    funext a b
    have := congrFun (congrFun e a) b
    simpa [bC, bD, Matrix.mul_apply] using this
  · rintro ⟨v, hv, e⟩
    refine ⟨v, hv, ?_⟩
    ext a b
    have := congrFun (congrFun e a) b
    simpa [bC, bD, Matrix.mul_apply] using this

end GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
