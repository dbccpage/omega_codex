import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaximalCompactMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : GodementJacquet.St_nu → IwasawaDecompositionBounds₂ → ExistsUnitaryProbabilityMeasure := by
  intro hnu hiw 𝕜 _ n
  obtain ⟨hc, h1, h2, -, -⟩ := hiw 𝕜 n
  let J : Subgroup (GL (Fin n) 𝕜) :=
    { carrier := {o | IsUnitaryGL o}
      mul_mem' := fun {a b} ha hb => (h2 a ha).2.2.2 b hb
      one_mem' := h1
      inv_mem' := fun {a} ha => (h2 a ha).2.2.1 }
  obtain ⟨ν, hν⟩ := hnu 𝕜 n J hc
  exact ⟨ν, hν.prob, hν.ae, fun κ hκ => hν.inv κ hκ⟩

end GeneralLinearForms.Proofs₂.MaximalCompactMeasure
