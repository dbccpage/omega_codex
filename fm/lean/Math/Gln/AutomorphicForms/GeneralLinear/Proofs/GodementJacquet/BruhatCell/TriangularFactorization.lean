import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.BigBruhatCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂

variable {F : Type} [Field F] {n : ℕ}

abbrev IndicesUpTo (a : Fin n) : Type := {i : Fin n // i ≤ a}
def sb (a : Fin n) (M : Matrix (Fin n) (Fin n) F) : Matrix (IndicesUpTo a) (IndicesUpTo a) F := M.submatrix Subtype.val Subtype.val
def MinorInverseRowMatrix (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  of fun a i => if h : i ≤ a then (sb a M)⁻¹ ⟨a, le_rfl⟩ ⟨i, h⟩ else 0
def HasNonzeroMinors (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ a, (sb a M).det ≠ 0

theorem sum_le (a : Fin n) (G : Fin n → F) (h : ∀ i, ¬ i ≤ a → G i = 0) : ∑ i, G i = ∑ i : IndicesUpTo a, G i.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin n => i ≤ a) (fun x => by simp) G]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => h i fun h' => hi (by simp [h'])).symm

theorem z_low {M : Matrix (Fin n) (Fin n) F} (hM : HasNonzeroMinors M) (a b : Fin n) (h : b ≤ a) :
    (MinorInverseRowMatrix M * M) a b = if a = b then 1 else 0 := by
  rw [Matrix.mul_apply, sum_le a _ fun i hi => by simp [MinorInverseRowMatrix, hi]]
  have : ∀ i : IndicesUpTo a, MinorInverseRowMatrix M a i.1 * M i.1 b = (sb a M)⁻¹ ⟨a, le_rfl⟩ i * sb a M i ⟨b, h⟩ := fun i => by
    simp [MinorInverseRowMatrix, sb, i.2]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM a)), Matrix.one_apply]
  simp [Subtype.ext_iff]

theorem Rm_apply_eq_zero_of_lt (M : Matrix (Fin n) (Fin n) F) (a c : Fin n) (h : a < c) : MinorInverseRowMatrix M a c = 0 := by
  simp [MinorInverseRowMatrix, not_le.2 h]

theorem sb_mul_of_lowerTriangular (a : Fin n) (L Z : Matrix (Fin n) (Fin n) F) (hL : ∀ i c, i < c → L i c = 0) :
    sb a (L * Z) = sb a L * sb a Z := by
  ext i j
  show (L * Z) i.1 j.1 = _
  rw [Matrix.mul_apply, Matrix.mul_apply,
    sum_le a _ fun l hl => by rw [hL i.1 l (lt_of_le_of_lt i.2 (not_le.1 hl)), zero_mul]]
  rfl

theorem det_uni (Z : Matrix (Fin n) (Fin n) F) (hZ : ∀ a b, b ≤ a → Z a b = if a = b then 1 else 0) : Z.det = 1 := by
  rw [det_of_isUpperTriangular (M := Z) (fun i j h => by
    have h' : j < i := h
    rw [hZ i j h'.le, if_neg (ne_of_gt h')])]
  exact Finset.prod_eq_one fun i _ => by rw [hZ _ _ le_rfl, if_pos rfl]

theorem hasNonzeroMinors_lowerTriangular_mul_unipotent (L Z : Matrix (Fin n) (Fin n) F) (hL : ∀ i c, i < c → L i c = 0) (hd : ∀ i, L i i ≠ 0)
    (hZ : ∀ a b, b ≤ a → Z a b = if a = b then 1 else 0) : HasNonzeroMinors (L * Z) := fun a => by
  rw [sb_mul_of_lowerTriangular a L Z hL, det_mul, det_of_isLowerTriangular (sb a L) (fun i j h => hL _ _ h),
    det_of_isUpperTriangular (M := sb a Z) (fun i j h => by
      have h' : j.1 < i.1 := h
      show Z i.1 j.1 = 0
      rw [hZ i.1 j.1 h'.le, if_neg (ne_of_gt h')])]
  have : ∀ i : IndicesUpTo a, sb a Z i i = 1 := fun i => by
    show Z i.1 i.1 = 1
    rw [hZ _ _ le_rfl, if_pos rfl]
  simp only [this, Finset.prod_const_one, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hd _

open TriangularSubgroupsLongWeyl in
theorem exists_eq_uni_mul_dg_of_mem_UT {b : GL (Fin n) F} (hb : b ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) F))) :
    ∃ y t, Uni y ∧ (∀ i, (t i : F) = b.val i i) ∧ b = y * dg t := by
  let t : Fin n → Fˣ := fun i => Units.mk0 (b.val i i) (diag_ne hb i)
  refine ⟨b * (dg t)⁻¹, t, ?_, fun _ => rfl, by rw [inv_mul_cancel_right]⟩
  intro a c hc
  have : (b * (dg t)⁻¹).val a c = b.val a c * (b.val c c)⁻¹ := by
    rw [Units.val_mul]
    show (b.val * (diagonal fun i => (((t i)⁻¹ : Fˣ) : F))) a c = _
    rw [Matrix.mul_diagonal]; simp [t]
  rw [this]
  rcases hc.lt_or_eq with h | h
  · rw [mem_upperTriangularGL_iff.1 hb a c h, zero_mul, if_neg (ne_of_gt h)]
  · subst h; rw [if_pos rfl, mul_inv_cancel₀ (diag_ne hb _)]

theorem wl_mul_apply₂ (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) : ((wl n : GL (Fin n) F).val * X) i j = X (Fin.rev i) j := by
  simp [wl, Matrix.mul_apply, Matrix.one_apply]

end GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
