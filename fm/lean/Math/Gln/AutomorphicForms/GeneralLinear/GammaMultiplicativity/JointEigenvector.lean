import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def EigenvectorOfJointEigenfunctional : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (ι : Type) (T : ι → Module.End ℂ E) (c : ι → ℂ) (l : Module.Dual ℂ E), (∀ i j, Commute (T i) (T j)) → l ≠ 0 →
  (∀ i y, l (T i y) = c i * l y) → ∃ x : E, x ≠ 0 ∧ ∀ i, T i x = c i • x
def IwahoriSumOnBorelEquivariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) ϖ (i : ℕ) (α : List ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), Unif v ϖ → i ≤ n → α.length = n → (∀ y g, Uni y → F (y * g) = F g) →
  (∀ (t : Fin n → (v.adicCompletion k)ˣ) g, F (dg t * g) = (∏ j : Fin n, chU v α j (t j) * ((‖(t j).val‖ ^ (((n : ℝ) - 1) / 2 - j.val) : ℝ) : ℂ)) * F g) →
  ∀ g, ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (uni (IwahoriForms.lf v b) * blockScalarDiagonal i ϖ * g) = ((√(q v) ^ (i * (n - i)) : ℝ) * (α.take i).prod) * F g

end GeneralLinearForms.GammaMultiplicativity
