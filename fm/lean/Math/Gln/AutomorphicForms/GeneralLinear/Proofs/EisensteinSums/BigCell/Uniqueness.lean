import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Blocks

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

theorem main : BigCellFactorsUnique := by
  intro R _ i l u u' a a' d d' x x' h
  have h0 := congrArg Units.val h
  rw [bigCell_val_eq_fromBlocks, bigCell_val_eq_fromBlocks] at h0
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 ((reindex finSumFinEquiv (eC i l)).injective h0)
  have hd : d = d' := Units.ext h3
  subst hd
  have hx : xm x = xm x' := by
    have := congrArg (fun M => d.inv * M) h4
    simpa [← Matrix.mul_assoc, d.inv_val] using this
  have hu : um u = um u' := by
    have := congrArg (fun M => M * d.inv) h1
    simpa [Matrix.mul_assoc, d.val_inv] using this
  rw [hx, hu] at h2
  exact ⟨eq_of_um_eq hu, Units.ext (add_right_cancel h2), rfl, eq_of_xm_eq hx⟩

end GeneralLinearForms.Proofs₂.BigCellUniqueness
