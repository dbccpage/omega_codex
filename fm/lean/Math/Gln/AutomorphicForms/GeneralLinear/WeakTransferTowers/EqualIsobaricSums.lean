import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Towers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def EqualIsobaricSumsPoleOrders : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (ι κ : Type) [Fintype ι] [Fintype κ] (g : ι → Form k) (x : ι → ℝ) (g' : κ → Form k) (x' : κ → ℝ) (o : ι → ℂ → ℤ) (o' : κ → ℂ → ℤ),
  (∀ᶠ u in cofinite, ∃ (b : ι → Multiset ℂ) (b' : κ → Multiset ℂ), (∀ i, Sat u (g i).φ (b i)) ∧ (∀ j, Sat u (g' j).φ (b' j)) ∧
    ∑ i, (b i).map (fun z : ℂ => z * (q u ^ (-x i) : ℝ)) = ∑ j, (b' j).map fun z : ℂ => z * (q u ^ (-x' j) : ℝ)) →
  (∀ i, HasRationalZetaIntegral v (g i) (o i)) → (∀ j, HasRationalZetaIntegral v (g' j) (o' j)) → ∀ z ≠ 0, ∑ i, o i (z * (q v ^ x i : ℝ)) = ∑ j, o' j (z * (q v ^ x' j : ℝ))

end GeneralLinearForms.WeakTransferTowers
