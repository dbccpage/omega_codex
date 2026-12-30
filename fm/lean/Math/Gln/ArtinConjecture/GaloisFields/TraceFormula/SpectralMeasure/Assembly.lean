import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Transfer
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.SumOverSlices
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.DyadicSum
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.ZeroSlices
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.AdelicMeasuresSpectralDensities

theorem unrEx_psi (h : ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc) : UnrEx := fun k _ _ r Z =>
  let ⟨S₀, hS⟩ := (h k r Z).2
  ⟨S₀, hS S₀ subset_rfl⟩

theorem lam_of (hFib : ConfigurationStrongMultiplicityOne) (hCov : SumDatumIsConfigurationDatum) (hCnt : CountableNormalisedCuspForms) : ArtinGalois.ConditionalImplications.SliceMeasureOfTowerNorm := by
  unfold ArtinGalois.ConditionalImplications.SliceMeasureOfTowerNorm ArtinGalois.ConditionalImplications.SliceMeasureOfMeasurability
  intro hTN hPsi hFO hTr hXM
  exact assemble (xfer_of_xFib_xCov_xCnt_borelSectionOrbits hFib hCov hCnt borelSection_exists hTN hFO) glue (zeroSl_of (unrEx_psi hPsi)) dyadicSliceSum

theorem lam_of_cov (hCov : SumDatumIsConfigurationDatum) : ArtinGalois.ConditionalImplications.SliceMeasureOfTowerNorm := lam_of configuration_strong_multiplicity_one hCov countable_normalisedForms
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
