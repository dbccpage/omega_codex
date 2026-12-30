import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.UnipotentMeansShear

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply uni_add)

section pure
variable {R : Type} [CommRing R] {i : ℕ}

def low (j : GL (Fin (i + 1)) R) (h : Uni j) (h' : Uni j⁻¹) : GL (Fin i) R :=
  ⟨of fun s t => j.val s.succ t.succ, of fun s t => (j⁻¹).val s.succ t.succ, by
    ext s t
    have : (j * j⁻¹).val s.succ t.succ = (1 : Matrix (Fin (i + 1)) (Fin (i + 1)) R) s.succ t.succ := by rw [mul_inv_cancel]; rfl
    rw [Units.val_mul, mul_apply, Fin.sum_univ_succ, h s.succ 0 (Fin.zero_le _), if_neg (Fin.succ_ne_zero s), zero_mul, zero_add] at this
    rw [mul_apply]
    simpa [one_apply] using this, by
    ext s t
    have : (j⁻¹ * j).val s.succ t.succ = (1 : Matrix (Fin (i + 1)) (Fin (i + 1)) R) s.succ t.succ := by rw [inv_mul_cancel]; rfl
    rw [Units.val_mul, mul_apply, Fin.sum_univ_succ, h' s.succ 0 (Fin.zero_le _), if_neg (Fin.succ_ne_zero s), zero_mul, zero_add] at this
    rw [mul_apply]
    simpa [one_apply] using this⟩

def row (j : GL (Fin (i + 1)) R) : Blk (i + 1) 1 → R := fun p => j.val p.1.1 p.1.2

theorem dec (j : GL (Fin (i + 1)) R) (h : Uni j) (h' : Uni j⁻¹) : j = io (low j h h') * uni (row j) := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, mul_apply, Fin.sum_univ_succ]
  induction a using Fin.cases with
  | zero =>
    simp only [io_val_zero_zero, io_val_zero_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    rw [uni_apply, blk_apply]
    induction b using Fin.cases with
    | zero => rw [h 0 0 le_rfl]; simp
    | succ t => rw [if_neg (Fin.succ_ne_zero t).symm, dif_pos (by simp), zero_add]; rfl
  | succ s =>
    simp only [io_val_succ_zero, io_val_succ_succ, zero_mul, zero_add, uni_apply, blk_apply]
    induction b using Fin.cases with
    | zero => rw [h s.succ 0 (Fin.zero_le _), if_neg (Fin.succ_ne_zero s)]; simp [Fin.succ_ne_zero]
    | succ t => simp [low]

theorem io_mul_uni_eq_uni_sh_mul_io (a : GL (Fin i) R) (x : Blk (i + 1) 1 → R) : io a * uni x = uni (sh a⁻¹ x) * io a := by
  have := unipotent_mul_lowerEmbedding x a⁻¹
  rw [lowerEmbedding_inv] at this
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, this, mul_inv_cancel_left]
end pure

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem dec_mem (hm : St_mat) {r : ℤ} {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {J' : Subgroup (GL (Fin i) (v.adicCompletion k))}
    (hJ : IsNr v r J) (hJ' : IsNr v r J') {j : GL (Fin (i + 1)) (v.adicCompletion k)} (hj : j ∈ J) :
    ∃ y₀ ∈ J', ∃ x₀ : Blk (i + 1) 1 → v.adicCompletion k, uni x₀ ∈ J ∧ j = io y₀ * uni x₀ := by
  obtain ⟨h1, h2⟩ := (hJ j).1 hj
  have h1' := U_inv (hm _ _) h1
  have hy : low j h1 h1' ∈ J' := by
    refine (hJ' _).2 ⟨fun s t hst => ?_, fun s t hst => ?_⟩
    · show j.val s.succ t.succ = _
      rw [h1 s.succ t.succ (by simpa using hst)]; simp
    · show ‖j.val s.succ t.succ‖ ≤ _
      have := h2 s.succ t.succ (by simpa using hst)
      have e : ((t.succ.val : ℤ) - (s.succ.val : ℤ)) = (t.val : ℤ) - s.val := by simp
      rwa [e] at this
  refine ⟨_, hy, row j, ?_, dec j h1 h1'⟩
  refine (hJ _).2 ⟨uni_uni _, fun a b hab => ?_⟩
  rw [uni_apply, if_neg hab.ne, zero_add, blk_apply]
  split_ifs with hh
  · exact h2 a b hab
  · rw [norm_zero]; exact (norm_nonneg _).trans (h2 a b hab)
end GeneralLinearForms.Proofs₂.UnipotentMeanProductFormula
