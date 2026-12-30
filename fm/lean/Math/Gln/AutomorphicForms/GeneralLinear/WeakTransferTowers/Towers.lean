import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.UnramifiedCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WeakTransferTowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries

def St_flat : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (D : Fin r → RealIsobaricSum k) (x : Fin r → ℝ), ∃ Y : RealIsobaricSum k, ∀ v (a : Fin r → Multiset ℂ), (∀ j, (D j).HasIsobaricSatakeParameters v (a j)) →
  Y.HasIsobaricSatakeParameters v (∑ j, (a j).map fun z : ℂ => z * (q v ^ (-x j) : ℝ))
def WeakLiftsCompose : Prop := ∀ (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K] [NumberField K] [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K], HasL F E → HasL E K → HasL F K
def WeakInductionsCompose : Prop := ∀ (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K] [NumberField K] [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K], HasWeakInductions F E → HasWeakInductions E K → HasWeakInductions F K

end GeneralLinearForms.WeakTransferTowers
