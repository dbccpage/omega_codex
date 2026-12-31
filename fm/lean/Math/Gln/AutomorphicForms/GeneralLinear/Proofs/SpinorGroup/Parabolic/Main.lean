import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Parabolic.MembershipCriterion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem main : St_rel → St_row → AllLeviEmbeddingProperties → AllWeylElementProperties → St_nn → St_act → AllParabolicSubgroupProperties := by
  intro hrel hrow hmt hwi hnn hact R _ n d
  have hr := hrel R n
  have hm := hmt R n
  have hw := hwi R n
  have hn := hnn R n d
  exact
    { mul := ⟨parabolicElement_one₂ hm hn, parabolicElement_mul₃ hm hn⟩
      inv := parabolicElement_inv₃ hact hm hn
      inj := parabolicElement_injective hr hm hn
      mem := parabolicElement_mem_spinorGroup hm hn
      row := pp_mul_oo_row_eq_smul hm hn
      par := par hrow hr hm hn
      ent := pp_inv_mul_nb_entries hact hr hm hn
      det := det_pp_sq_eq_pow hm hw hn }

end GeneralLinearForms.Proofs₂.SpinorParabolic
