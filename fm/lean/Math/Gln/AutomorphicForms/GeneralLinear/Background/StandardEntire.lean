import Gln.AutomorphicForms.GeneralLinear.Background.PairContinuationPole

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.DirichletMeans
open GeneralLinearForms.SatakeSystemBackground

def EntStd : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (f : Form F) (a : Pl F → Multiset ℂ), Par f S a →
  ∃ (H : ℂ → ℂ) (u : ℝ) (m : ℕ), Differentiable ℂ H ∧ Cont S a (fun _ => {1}) H u m ∧ Pole S a (fun _ => {1}) u m

end GeneralLinearForms.DirichletMeans
