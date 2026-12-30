import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.IwahoriMatrices

open NumberField IsDedekindDomain

noncomputable section
namespace GeneralLinearForms.Proofs₂.TypeSubgroup

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_base → GeneralLinearForms.ConverseTheoremPreliminaries.St_ty1 := fun _ k _ _ m v δ =>
  pure_main (K := v.adicCompletion k) m δ

end GeneralLinearForms.Proofs₂.TypeSubgroup
