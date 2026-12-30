import Gln.AutomorphicForms.GeneralLinear.Background.WeakLiftConsequences
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LiftsWithoutProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def PoleOrderSumOfProducts : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (r : ℕ) (c : Fin r → Form k) (d : Form k) (W : RealIsobaricSum k) (β : List ℂ) (o : Fin r → ℂ → ℤ) (o' : Fin W.r → ℂ → ℤ),
  (∀ᶠ u in cofinite, ∃ (a : Fin r → Multiset ℂ) (b : Multiset ℂ), (∀ i, Sat u (c i).φ (a i)) ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (∑ i, ten (a i) b)) → HasIwahoriExponents v d β → (∀ i, HasRationalZetaIntegral v (c i) (o i)) → (∀ i, HasRationalZetaIntegral v (W.f i) (o' i)) →
  ∀ z ≠ 0, ∑ i, o' i (z * (q v ^ W.x i : ℝ)) = ∑ i, (β.map fun b => o i (z / b)).sum
def St_c6G : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form k) (D : RealIsobaricSum K), WeakInduction k K → Eigen f → WeakTransferTowers.WLf f D → D.Unitary ∧ D.rank = f.n ∧
  ∀ (w : Pl K) (α : List ℂ), HasIwahoriExponents (w.under (𝓞 k)) f α → ExactTransfers.HasIwahoriParameters D w ((α : Multiset ℂ).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def WeakLiftInductionConsequencesHold : Prop := WeakLiftInductionConsequences
def St_Thm : Prop := LastThm

end GeneralLinearForms.LiftsWithoutProducts
