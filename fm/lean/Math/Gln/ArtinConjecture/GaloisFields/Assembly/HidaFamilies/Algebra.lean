import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.AlgebraStatement
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Reducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ResidualReducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HypersurfaceReducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HeightOne
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.NormalTensorProduct
import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.AlternatingTrace
import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.Syzygies
import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.FreenessAndValue
import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.Integrality
import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.Shift
import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.Degree
set_option autoImplicit false
namespace ArtinGaloisProofs.FAsm_alg
open ArtinGalois.FA

theorem normal2 : NormalDomainTensorNormal :=
  have hflat : PowerSeriesExtensionFlat := powerSeriesExtensionFlat_holds
  have hF : TensorReducedFaithful := faithfulReducedOfFlat_holds hflat
  have h1 : TensorReducedHeightOneKernel := heightOneReducedOfCoprimeCase_holds hF (charPReducedOfFlat_holds hflat) (coprimeKernelReducedOfFaithful_holds hF)
  normalityOfFaithfulReduced_holds hflat hF (conductorOfFlat_holds hflat) (valuativeOfFlatHeightOneReduced_holds hflat h1)

theorem twisted : TwistedTraceLemmaSpecialPrime :=
  fixed_point_derivations_variant_holds regular_power_series_setup_holds
    (fixed_point_derivations_core_holds semilinearTrace_freeness_holds twistedTraceIntegral_holds semilinearTrace_value_holds alternating_trace_holds regularLocalSyzygyFree_holds)

end ArtinGaloisProofs.FAsm_alg

theorem ArtinGalois.FA.algAll_holds : ArtinGalois.FA.AlgAll := by
  unfold ArtinGalois.FA.AlgAll
  exact ⟨ArtinGalois.FA.normal_tensorProduct_holds ArtinGaloisProofs.FAsm_alg.normal2, ArtinGaloisProofs.FAsm_alg.normal2, ArtinGaloisProofs.FAsm_alg.twisted,
    ArtinGalois.FA.gauss_norm_lemma_holds, ArtinGalois.FA.f_degree_holds, ArtinGalois.FA.finite_extension_roots_holds⟩
