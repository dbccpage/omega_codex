import Gln.AutomorphicForms.GeneralLinear.LabelledPrincipalSeries.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LabelledPrincipalSeries

def St_X3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (f : Form k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (ξ : CharactersOfLevelTrivialAt v ϖ t) o, IsUniformiserAndLevel v ϖ t → HasFullPrincipalSeriesRelations f L → GivesTwistPoleOrders f ξ o →
  ∀ z : ℂ, z ≠ 0 → o z = (L.count (ξ, z) : ℤ) - L.count (ξ, z / q v)
def TwistedOrdersFromExponentList : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (f : Form k) (o : CharactersOfLevelTrivialAt v ϖ t → ℂ → ℤ), IsUniformiserAndLevel v ϖ t → Eigen f → (∀ ξ, GivesTwistPoleOrders f ξ (o ξ)) →
  ∃ (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (p : CharactersOfLevelTrivialAt v ϖ t → Multiset ℂ), (∀ x ∈ L, x.2 ≠ 0) ∧ (∀ ξ, (0 : ℂ) ∉ p ξ) ∧ L.length ≤ f.n ∧ (L.length = f.n → HasFullPrincipalSeriesRelations f L) ∧
    ((∀ x : (v.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → ∀ y, f.φ (y * finitePlaceEmbedding v (blockScalarDiagonal f.n x)) = f.φ y) → L.length + 1 ≠ f.n) ∧
    ∀ ξ, ∀ z : ℂ, z ≠ 0 → o ξ z = (L.count (ξ, z) : ℤ) - L.count (ξ, z / q v) - (p ξ).count z
def TwistedOrdersMultiplicativity : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) ϖ t (c d : Form k) (W : RealIsobaricSum k) (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (o : CharactersOfLevelTrivialAt v ϖ t → ℂ → ℤ) (o' : Fin W.r → ℂ → ℤ), IsUniformiserAndLevel v ϖ t →
  IsWeakProduct c d W → HasFullPrincipalSeriesRelations d L → (∀ ξ, GivesTwistPoleOrders c ξ (o ξ)) → (∀ i, HasRationalZetaIntegral v (W.f i) (o' i)) → ∀ z : ℂ, z ≠ 0 → ∑ i, o' i (z * (q v ^ W.x i : ℝ)) = (L.map fun x => o x.1⁻¹ (z / x.2)).sum

end GeneralLinearForms.GammaMultiplicativity
