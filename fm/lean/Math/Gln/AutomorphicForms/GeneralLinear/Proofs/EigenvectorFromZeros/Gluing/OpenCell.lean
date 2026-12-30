import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.OpenCellDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.GluingOpenCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : St_cell := by
  intro k _ _ m y U hU
  have hV := (Units.isOpenEmbedding_val (R := Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))).isOpenMap.image_mem_nhds hU
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k), E = Matrix.diagonal fun i => if i.val < m then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Gt, hG⟩ : ∃ Gt : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k), Gt = fun t => y.val + algebraMap ℝ (EE k) t • E := ⟨_, rfl⟩
  have cG : Continuous Gt := by
    rw [hG]
    exact continuous_const.add ((continuous_algebraMap ℝ (EE k)).smul continuous_const)
  have G0 : Gt 0 = y.val := by rw [hG]; show y.val + algebraMap ℝ (EE k) 0 • E = _; rw [map_zero, zero_smul, add_zero]
  have h1 : Gt ⁻¹' (Units.val '' U) ∈ 𝓝 (0 : ℝ) := cG.continuousAt.preimage_mem_nhds (by rw [G0]; exact hV)
  obtain ⟨t, ht1, ht2⟩ := ((infinite_of_mem_nhds (0 : ℝ) h1).sdiff (unit_fin k (y.val.submatrix Fin.castSucc Fin.castSucc))).nonempty
  obtain ⟨g, gU, hg⟩ := ht1
  have hu : IsUnit (g.val.submatrix Fin.castSucc Fin.castSucc).det := by
    have := not_not.1 ht2
    convert this using 2
    rw [hg, hG, hE]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.castSucc_inj, Fin.val_castSucc, i.2, if_true]
    split_ifs <;> simp
  obtain ⟨ρ, p, hp, e⟩ := alg g hu
  exact ⟨ρ, p, hp, e ▸ gU⟩

end GeneralLinearForms.Proofs₂.GluingOpenCell
