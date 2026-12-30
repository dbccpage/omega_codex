import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.IsobaricUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

section
variable {k : Type} [Field k] [NumberField k]
def IsSum (Θ : CuspFormTheory) (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k)) : Prop := ∀ x ∈ m, Θ.Cusp S x.2 ∧ ∀ v ∈ S, x.2 v = 0
def ev (m : Multiset (ℝ × Sys k)) (v : Pl k) : Multiset ℂ := m.bind fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))
variable (k) {k' : Type} [Field k'] [NumberField k'] [Algebra k k']
def AreConjugatePlaces₃ (w w' : Pl k') : Prop := w ≠ w' ∧ w.under (𝓞 k) = w'.under (𝓞 k)
variable (k')
end

def St_uniq : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) m m', IsSum Θ S m → IsSum Θ S m' →
  (∀ᶠ v in cofinite, ev m v = ev m' v) → m = m'
def St_split : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (κ : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k')),
  QuadLaw k' κ S → Over S S' → ∃ w ∉ S', ∃ w', AreConjugatePlaces₃ k w w'

def St_law : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], Module.finrank k k' = 2 →
  (∀ v : Pl k, (Split k' v ∨ Inert k' v) ↔ ∀ w : Pl k', w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1) ∧
  ∀ᶠ v : Pl k in cofinite, Split k' v ∨ Inert k' v

end GeneralLinearForms.IsobaricUniqueness
