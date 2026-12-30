import Gln.AutomorphicForms.GeneralLinear.TemperedProducts.Statement
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.Background.RefinedMultiplicityOne

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.TraceMeans
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings

def St_mean : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)), (∀ σ : ℝ, 1 < σ → Summable fun v : Pl k => Real.log (q v) * q v ^ (-σ)) ∧ ∀ a b, satakeSystemTheory.Cusp S a → satakeSystemTheory.Cusp S b → (∀ v ∉ S, ∀ z ∈ a v + b v, ‖z‖ = 1) →
  Tendsto (mean S fun v => (a v).sum * conj (b v).sum) (𝓝[>] 1) (𝓝 (if EqOff S a b then 1 else 0))
def RefinedMultiplicityOneStatement : Prop := RefinedMultiplicityOne
def St_word : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (w : List (SatakeSystemBackground.Sys k)), ProdOff satakeSystemTheory S → (∀ a ∈ w, satakeSystemTheory.Cusp S a ∧ ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1) →
  ∃ m : Multiset (SatakeSystemBackground.Sys k), (∀ c ∈ m, satakeSystemTheory.Cusp S c ∧ ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1) ∧ ∀ v ∉ S, (w.map fun a => (a v).sum).prod = (m.map fun c => (c v).sum).sum
def WeightedSumsLimitCriterion : Prop := ∀ (ι α : Type) (l : Filter α) (r : ℕ) (x : ι → Fin r → ℂ) (w : α → ι → ℝ) (R : ℝ), (∀ v, ‖x v‖ ≤ R) → (∀ᶠ σ in l, (∀ v, 0 ≤ w σ v) ∧ Summable (w σ)) →
  (∀ e e' : Fin r → ℕ, ∃ c, Tendsto (fun σ => ∑' v, (∏ i, x v i ^ e i * conj (x v i) ^ e' i) * w σ v) l (𝓝 c)) → ∀ φ : (Fin r → ℂ) → ℂ, Continuous φ → ∃ c, Tendsto (fun σ => ∑' v, φ (x v) * w σ v) l (𝓝 c)
def St_law : Prop := SysLaw

end GeneralLinearForms.TraceMeans
