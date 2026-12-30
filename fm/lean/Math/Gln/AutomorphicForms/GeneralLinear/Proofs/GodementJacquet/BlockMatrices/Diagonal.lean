import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockMatrices.UnipotentTriangular

open Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → AllBlockMatrixIdentities := fun _ _ _ _ _ _ =>
  { mul := f_mul
    det := f_det
    val := fun a d => ⟨rfl, tinv_bl_eq_bl_tinv a d, f_ex a d, f_gam a d⟩
    map := fun _ _ a d => ⟨fun f => f_map_gl f a d, fun f => ⟨embedding_blockDiag f a d, emb_tinv_eq_tinv_emb f a, f_emb_uni f⟩⟩
    dg := diagonalUnit_eq_blockDiag
    diagonalEqBlock := dia_eq_bl_dia_one
    uni := f_uni
    add := f_add }

end GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
