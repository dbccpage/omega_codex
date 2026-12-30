import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffVector

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays

def CutoffDataExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (l₀ l : ℕ), c ≠ 0 → l₀ ≤ l → l < n → S.Nonempty → IsModulus₂ S M₀ →
  ∃ μ M U, UnipotentCutoffData (n := n) c S M₀ l₀ l μ M U

end GeneralLinearForms.EisensteinSums
