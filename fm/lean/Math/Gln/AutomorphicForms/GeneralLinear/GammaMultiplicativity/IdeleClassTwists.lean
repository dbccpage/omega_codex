import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

def ExistsTwistOfEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) (θ : (Ad k)ˣ →* ℂ), IsChar θ → Eigen f → ∃ f' : Form k, Twf f θ f'
def TwistedOrderUnderTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (c c' : Form k) (θ : (Ad k)ˣ →* ℂ) (η ξ : CharactersOfLevelTrivialAt v ϖ t) o, IsChar θ → (∀ x, cu θ v x = ((η.1 x)⁻¹ : ℂˣ)) → Twf c θ c' → GivesTwistPoleOrders c (η * ξ) o → GivesTwistPoleOrders c' ξ o
def WeakProductTwist : Prop := ∀ (k : Type) [Field k] [NumberField k] (c d c' : Form k) (W : RealIsobaricSum k) (θ : (Ad k)ˣ →* ℂ) (F' : Fin W.r → Form k), IsWeakProduct c d W → Twf c θ c' → (∀ i, Twf (W.f i) θ (F' i)) → IsWeakProduct c' d ⟨W.r, F', W.x⟩
def MultiplicityInListProduct : Prop := ∀ (A : Type) [CommGroup A] (L L' : List (A × ℂ)) (η : A) (z : ℂ), (∀ y ∈ L', y.2 ≠ 0) →
  (L'.map fun y => (L.count (η * y.1⁻¹, z / y.2) : ℤ)).sum = (((L : Multiset (A × ℂ)).bind fun x => (L' : Multiset (A × ℂ)).map fun y => x * y).count (η, z) : ℤ)
def ShiftedMultiplicityDifferences : Prop := ∀ (A : Type) [CommGroup A] (Q : ℝ) (r : ℕ) (γ : Fin r → List (A × ℂ)) (x : Fin r → ℝ) (p : Fin r → A → Multiset ℂ) (n : Fin r → ℕ) (N : Multiset (A × ℂ)), 1 < Q → (∀ i, ∀ y ∈ γ i, y.2 ≠ 0) → (∀ i η, (0 : ℂ) ∉ p i η) → (∀ y ∈ N, y.2 ≠ 0) →
  (∀ i, (γ i).length ≤ n i) → ∑ i, n i = N.card →
  (∀ (η : A) (z : ℂ), z ≠ 0 → ∑ i, (((γ i).count (η, z * (Q ^ x i : ℝ)) : ℤ) - (γ i).count (η, z * (Q ^ x i : ℝ) / Q) - (p i η).count (z * (Q ^ x i : ℝ))) = (N.count (η, z) : ℤ) - N.count (η, z / Q)) →
  (∀ i, (γ i).length = n i) ∧ ∑ i, ((γ i : Multiset (A × ℂ)).map fun y => (y.1, y.2 * ((Q ^ (-x i) : ℝ) : ℂ))) = N

end GeneralLinearForms.GammaMultiplicativity
