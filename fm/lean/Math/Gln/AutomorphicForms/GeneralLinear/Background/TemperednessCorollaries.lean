import Gln.AutomorphicForms.GeneralLinear.Background.ExactWeakTransfers
import Gln.AutomorphicForms.GeneralLinear.Background.RefinedMultiplicityOne

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.DirichletMeans

def LastCor : Prop := (∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) → C2 k → Corollaries k) ∧
  (LiftsAndProducts → HalfIntegralExponents → ExponentsAdd → FieldsBelow.TransfersInClass (fun _ _ _ => True) → ∀ (k₀ : Type) [Field k₀] [NumberField k₀], (∀ n, TemperedAlmostEverywhereInRank k₀ n) →
    ∀ (k : Type) [Field k] [NumberField k], Corollaries k ∧ (RiemannHypothesisCuspForms ℚ → RiemannHypothesisCuspForms k ∧ RiemannHypothesisForPairs₂ k))

end GeneralLinearForms.SatakeSystemBackground
