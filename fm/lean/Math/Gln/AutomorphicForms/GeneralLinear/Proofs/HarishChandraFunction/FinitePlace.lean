import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xiF
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi

theorem main : ReductionTheory.St_mat → GodementJacquet.St_nu → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lc2 → GodementJacquet.St_lin → ConverseTheoremPreliminaries.LocalCartanDecomposition → HarishChandraFunction.ExistsNonarchimedeanHarishChandraXi := by
  intro hmat hnu h1 h2 h3 h4 h5 k _ _ v m
  obtain ⟨_, ⟨μ, hμ⟩, -⟩ := h1 k v
  have L := h2 k v μ hμ
  have L2 := h3.2 k v
  refine xi (μ := μ) (Kp := KO v) hmat hnu ⟨hμ, one_pos, L.null, by simpa using L.scal, L2.nt, fun n => ?_,
    fun n => ⟨(L.cpt n).1, fun κ hκ => ⟨((L.cpt n).2 κ hκ).1, ((L.cpt n).2 κ hκ).2.1⟩⟩, L.iw, h5 k v, L2.perm, L2.up⟩ m
  obtain ⟨a, -, b, c⟩ := (h4 _ μ _ _ L).2 n n
  exact ⟨a, by simpa using b, by simpa using c⟩

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xiF
