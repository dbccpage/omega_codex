import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CompositumGaloisClosure
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.SolubleExtensions
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.SolubleTowerLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.SphericalVectors GeneralLinearForms.SatakeUniqueness GeneralLinearForms.WeakTransferTowers GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays
def TwistedLiftInductionPoleOrders : Prop := ∀ (F E : Type) [Field F] [NumberField F] [TrivialFieldCondition F] [AdeleTopologyProperties F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (f : Form F) (D : RealIsobaricSum E) (g₁ : Fin D.r → Form E) (μ : Form E) (c : Pl E → ℂ) (Y : RealIsobaricSum F) (Z : Fin D.r → RealIsobaricSum F) (W : Fin Y.r → RealIsobaricSum F)
  (oZ : ∀ j, Fin (Z j).r → ℂ → ℤ) (oW : ∀ m, Fin (W m).r → ℂ → ℤ), WLf f D → D.Unitary → (∀ w, Sat w μ.φ {c w}) → (∀ j w a, Sat w (D.f j).φ a → Sat w (g₁ j).φ (a.map (· * c w))) → IsWeakInduction μ Y → (∀ j, IsWeakInduction (g₁ j) (Z j)) → (∀ m, IsWeakProduct (Y.f m) f (W m)) →
  (∀ j a, HasRationalZetaIntegral v ((Z j).f a) (oZ j a)) → (∀ m i, HasRationalZetaIntegral v ((W m).f i) (oW m i)) → ∀ z ≠ 0, ∑ j, ∑ a, oZ j a (z * (q v ^ (Z j).x a : ℝ)) = ∑ m, ∑ i, oW m i (z * (q v ^ Y.x m : ℝ) * (q v ^ (W m).x i : ℝ))
end GeneralLinearForms.SolubleTowerLemmas
