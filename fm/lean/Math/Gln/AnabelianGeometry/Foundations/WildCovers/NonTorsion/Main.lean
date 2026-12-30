import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.FromGeometricStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.HolomorphicForm
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.ScaledFunction
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.PoleBound
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.SeriesAlgebra
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Completeness

universe u

namespace PadicSections
namespace Y

open B

theorem nonTorsion_of_curveAndCoverData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ)
    (hS : CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g)
    (hRR : RiemannRochSerreDualityFormsAlgClosed.{u}) (hRes : ResidueTheoremOnExpansion.{u})
    (hVY : KummerValueRootOfUnity.{u}) (hEx : PlaceExpansionExists.{u}) (hIn : BasePointHypothesesReduction.{u})
    (hL : IntegralFormLift.{u}) (hU : SubOneIsUniformizer.{u}) (hZ : IntegralFormExpansionAtBase.{u}) (hY : HolomorphicFormOnCover.{u})
    (hRo : RootOfUnityPadicIntegral) (hPi : NonunitChoiceForRootOfUnity) (hI : ScaledFunctionIntegralExpansion.{u}) (hKZ : ScaledFunctionZeroAtTranslate.{u}) :
    LemmaB K' FZ FY τ' zs :=
  nonTorsion_of_principalMultipleLocalData.{u, 0} K' FZ FY τ' zs
    (principalMultipleLocalData_of_curveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g hS hVY hEx
      (holomorphicFormExpansion_of_formOnCover hRR basePointFormExists_holds hIn hL hU hEx hZ hY) (scaledFunctionExpansion_of_integral_of_zero hRo hPi hI hKZ) hRes
      formPolesAtSinglePlace_holds expansionPowerProduct_holds binomialUnitSeriesValue_holds padicComplexInt_isAdicComplete)

end Y
end PadicSections
