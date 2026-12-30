import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FinitePlacePullback
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries RamanujanSelberg

theorem pull (hup : NumberFieldPlaces.St_up) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {P : Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl K in cofinite, P (w.under (𝓞 F)) := by
  obtain ⟨S', hS'⟩ := (hup F K).1 (Filter.eventually_cofinite.1 h).toFinset
  rw [Filter.eventually_cofinite]
  exact S'.finite_toSet.subset fun w hw => (hS' w).2 (by simpa using hw)

end GeneralLinearForms.Proofs₂.FinitePlacePullback
