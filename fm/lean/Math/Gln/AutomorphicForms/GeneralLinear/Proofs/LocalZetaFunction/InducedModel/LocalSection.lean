import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.NearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionOnCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i : ℕ}

theorem sv_on_cell_of_norm_le (hU : EisensteinSums.BigCellFactorsUnique) (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) u (a : GL (Fin i) (v.adicCompletion k))
    (d : GL (Fin 1) (v.adicCompletion k)) x' (hx : ∀ p, ‖x' p‖ ≤ ‖t‖) :
    sv v i F z t (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x') =
      exp ((Real.log ‖a.val.det‖ - i * Real.log ‖d.val.det‖) / 2 - z * Real.log ‖d.val.det‖) * F a := by
  have h : ∃ (a' : GL (Fin i) (v.adicCompletion k)) (d' : GL (Fin 1) (v.adicCompletion k)), ∃ u' x'',
      uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x' = uni (i := i) u' * bl a' d' * wb i 1 * uni (i := 1) x'' ∧ ∀ p, ‖x'' p‖ ≤ ‖t‖ :=
    ⟨a, d, u, x', rfl, hx⟩
  unfold sv; rw [dif_pos h]
  obtain ⟨u2, x2, e, -⟩ := h.choose_spec.choose_spec
  obtain ⟨-, ea, ed, -⟩ := hU _ i 1 _ _ _ _ _ _ _ _ e
  rw [← ed, ← ea]

theorem lr_cell u (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) x' :
    lr (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x') 0 = d.val.det := by
  unfold lr
  rw [bigCell_val_eq_fromBlocks, Matrix.det_fin_one]
  have e1 : (finSumFinEquiv (m := i) (n := 1)).symm (Fin.last i) = Sum.inr 0 := by
    rw [Equiv.symm_apply_eq]; ext; simp
  have e2 : (eC i 1).symm (0 : Fin (i + 1)) = Sum.inl 0 := by
    rw [Equiv.symm_apply_eq]; ext; simp [val_eC_inl]
  simp [reindex_apply, e1, e2]

theorem sectionMulLastRowEntry_on_cell (hU : EisensteinSums.BigCellFactorsUnique) (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (ξn : (v.adicCompletion k)ˣ →* ℂ) u
    (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)) x' (hx : ∀ p, ‖x' p‖ ≤ ‖t‖) :
    sectionMulLastRowEntry v i F z t ξn (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x') = ξn (GeneralLinearGroup.det d) *
      (exp ((Real.log ‖a.val.det‖ - i * Real.log ‖d.val.det‖) / 2 - z * Real.log ‖d.val.det‖) * F a) := by
  have h0 : lr (uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x') 0 ≠ 0 := by
    rw [lr_cell]; exact (GeneralLinearGroup.det d).ne_zero
  unfold sectionMulLastRowEntry
  rw [dif_pos h0, sv_on_cell_of_norm_le hU F z t u a d x' hx]
  congr 2
  exact Units.ext (lr_cell u a d x')

theorem mem_cell_of_sectionMulLastRowEntry_ne_zero (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (ξn : (v.adicCompletion k)ˣ →* ℂ) x
    (h : sectionMulLastRowEntry v i F z t ξn x ≠ 0) : ∃ (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)), ∃ u x',
      x = uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x' ∧ ∀ p, ‖x' p‖ ≤ ‖t‖ := by
  by_contra hc
  apply h
  unfold sectionMulLastRowEntry sv
  rw [dif_neg hc, mul_zero]

end GeneralLinearForms.Proofs₂.LocalSectionOnCell
