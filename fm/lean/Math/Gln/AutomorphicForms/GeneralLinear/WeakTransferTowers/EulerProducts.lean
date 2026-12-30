import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EqualIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def EulerProductLiftInduction : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (S : Finset (Pl F)) (S' : Finset (Pl E)) (a : Sys F) (b : Sys E) (L : ℂ → ℂ), Over S S' →
  IsEuler S' (fun w => eulerFactorPolynomial (ten (res E a w) ((b w).map (·⁻¹)))) L → IsEuler S (fun v => eulerFactorPolynomial (ten (a v) ((WhittakerExponentBound.ind E b v).map (·⁻¹)))) L
def St_rk : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (f : Form F) (D : RealIsobaricSum E), WLf f D → ∑ j, (D.f j).n = f.n

end GeneralLinearForms.WeakTransferTowers
