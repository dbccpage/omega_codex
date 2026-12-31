import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.InducedParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.PairGroupings GeneralLinearForms.WhittakerExponentBound

def St_prj : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (v : Pl F) (a : Sys K), (∀ β : Sys F, (0 : ℂ) ∉ β v → ind K (fun w => ten (a w) (res K β w)) v = ten (ind K a v) (β v)) ∧
  (∀ m : Multiset (ℝ × Sys K), ind K (IsobaricUniqueness.ev m) v = m.bind fun x => (ind K x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))) ∧ ind K (cj a) v = (ind K a v).map conj ∧ (∀ a', (∀ w, w.under (𝓞 F) = v → a w = a' w) → ind K a v = ind K a' v) ∧
  ∀ n, (∀ w, w.under (𝓞 F) = v → (a w).card = n) → n ≤ (ind K a v).card ∧ (ind K a v).card ≤ Module.finrank F K * n ∧ ((discr K : 𝓞 F) ∉ v.asIdeal → (ind K a v).card = Module.finrank F K * n)

end GeneralLinearForms.InducedParameters
