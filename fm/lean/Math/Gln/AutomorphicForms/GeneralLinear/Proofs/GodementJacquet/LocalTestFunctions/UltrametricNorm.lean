import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.DiscretelyValuedField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TateLocalIntegral

variable {F : Type} [NormedField F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {ι : Type} [Fintype ι]
variable {μ : Measure F} {ϖ : F} {r : ℝ}

theorem norm_eq_of_norm_sub_lt₅ (hc : Ctx μ ϖ r) {y t : F} (h : ‖y - t‖ < ‖t‖) : ‖y‖ = ‖t‖ := by
  apply le_antisymm
  · have := hc.um (y - t) t
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := hc.um (t - y) y
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1
    · linarith
    · exact h1

end GeneralLinearForms.GodementJacquet.TateLocalIntegral
