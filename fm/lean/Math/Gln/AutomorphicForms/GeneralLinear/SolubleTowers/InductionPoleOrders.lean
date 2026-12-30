import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Towers
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SeparatingByShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays

def WeakInductionPoleOrderSum : Prop := ∀ (F E : Type) [Field F] [NumberField F] [TrivialFieldCondition F] [AdeleTopologyProperties F] [Field E] [NumberField E] [TrivialFieldCondition E] [AdeleTopologyProperties E] [Algebra F E] (v : Pl F) (e : Form E) (Y : RealIsobaricSum F)
  (o : Pl E → ℂ → ℤ) (o' : Fin Y.r → ℂ → ℤ), Eigen e → IsWeakInduction e Y → (∀ w : Pl E, w.under (𝓞 F) = v → HasRationalZetaIntegral w e (o w)) → (∀ i, HasRationalZetaIntegral v (Y.f i) (o' i)) →
  ∀ z ≠ 0, ∑ i, o' i (z * (q v ^ Y.x i : ℝ)) = ∑ᶠ w ∈ {w : Pl E | w.under (𝓞 F) = v}, o w (z ^ w.asIdeal.inertiaDeg (𝓞 F))
def St_q2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Module.finrank F K = 2 → IsGalois F K ∧ Group.IsSolvable Gal(K/F)

end GeneralLinearForms.SolubleTowerLemmas
