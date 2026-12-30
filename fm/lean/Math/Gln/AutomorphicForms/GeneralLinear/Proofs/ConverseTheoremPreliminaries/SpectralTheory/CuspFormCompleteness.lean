import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspFormCompleteness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → St_ker → CuspidalSpectralCompletenessStep → St_nz → AveragingOverRealScalars → St_spec := by
  intro _ hker hsp1 hnz hzav k _ _ _ _ m h D hc hcu hli hp
  by_contra hD
  obtain ⟨a, b, D₁, c1, cu1, z1, i1, ne1, e1⟩ := hzav k m D h hc hcu hli hD
  obtain ⟨g, hg⟩ : ∃ g, D₁ g ≠ 0 := by
    by_contra hh
    exact ne1 (funext fun x => by_contra fun hx => hh ⟨x, hx⟩)
  obtain ⟨U, hU, hn⟩ := hnz k m D₁ g c1 hg
  obtain ⟨M, α, hM, hα, hs⟩ := hker k m U hU
  have h0 := hsp1 k m h M α D₁ hM hα c1 cu1 z1 i1 (fun φ hφ hP hz => by
    obtain ⟨C, hC⟩ := hφ.bdd
    have h1 := e1 (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.cont C hC)
      (fun γ g _ => hφ.inv γ g) hz
    exact h1.trans (hp φ hφ a b hP))
  exact hn M α hα hs (by rw [h0]; rfl)

end GeneralLinearForms.Proofs₂.CuspFormCompleteness
