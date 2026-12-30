import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IsobaricShifts.TensorProduct
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingNoShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_char → SatakeUniqueness.SatakeParametersUnique₂ → RankinSelbergIntegrals.SatakeTheoryBasicProperties → EulerProductPoles.St_ps → GodementJacquet.St_sq → GodementJacquet.CuspidalSumHasNoShift → WhittakerExponentBound.TemperedWeakProductHasNoShifts := by
  intro _ _ hU hapi hps hsq hns k _ _ d τ W hT hW i
  have hboth := hW.and hT
  have hfin : {u | ¬ ((∃ x y, Sat u d.φ x ∧ Sat u τ.φ y ∧ W.HasIsobaricSatakeParameters u (ten x y)) ∧ ∃ a, Sat u τ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1)}.Finite := hboth
  have hex : ∀ u, ∃ x y : Multiset ℂ, u ∉ hfin.toFinset → Sat u d.φ x ∧ Sat u τ.φ y ∧ W.HasIsobaricSatakeParameters u (ten x y) ∧ ∀ z ∈ y, ‖z‖ = 1 := by
    intro u
    by_cases h : (∃ x y, Sat u d.φ x ∧ Sat u τ.φ y ∧ W.HasIsobaricSatakeParameters u (ten x y)) ∧ ∃ a, Sat u τ.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
    · obtain ⟨⟨x, y, h1, h2, h3⟩, a, h4, h5⟩ := h
      exact ⟨x, y, fun _ => ⟨h1, h2, h3, by rw [hU k τ u y a h2 h4]; exact h5⟩⟩
    · exact ⟨0, 0, fun h' => absurd (hfin.mem_toFinset.2 h) h'⟩
  choose a b hab using hex
  have := GodementJacquet.UnitaryTensorNoShift.shift0 hapi hps hsq hns (S := hfin.toFinset) (c := d) (d := τ) (a := a) (b := b) (fun u hu => (hab u hu).1) (fun u hu => (hab u hu).2.1)
    (fun u hu => (hab u hu).2.2.2) W (fun u hu => (hab u hu).2.2.1) (-W.x i, W.f i) (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩)
  simpa using this

end GeneralLinearForms.Proofs₂.DoublingNoShift
