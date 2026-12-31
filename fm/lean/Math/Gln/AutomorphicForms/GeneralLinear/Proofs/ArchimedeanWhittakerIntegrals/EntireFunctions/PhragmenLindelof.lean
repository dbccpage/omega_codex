import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PhragmenLindelofStrip₃
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : PhragmenLindelofStrip₂ := by
  intro E a b M hE hab hM s h1 h2
  rcases hab.eq_or_lt with rfl | hlt
  · exact hM s (Or.inl (le_antisymm h2 h1))
  obtain ⟨C, hC⟩ := hE.2 a b
  refine PhragmenLindelof.vertical_strip (a := a) (b := b) hE.1.diffContOnCl
    ⟨0, div_pos Real.pi_pos (sub_pos.2 hlt), 0, ?_⟩ (fun z hz => hM z (Or.inl hz)) (fun z hz => hM z (Or.inr hz)) h1 h2
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [eventually_inf_principal]
  refine Eventually.of_forall fun z hz => ?_
  simpa using hC z hz.1.le hz.2.le

end GeneralLinearForms.Proofs₂.PhragmenLindelofStrip₃
