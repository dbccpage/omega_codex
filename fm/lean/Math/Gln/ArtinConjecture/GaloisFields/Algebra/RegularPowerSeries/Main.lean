import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.SpecialPrimeStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.DerivationUnique
set_option autoImplicit false
noncomputable section
open ArtinGaloisProofs.F8A_setup

theorem ArtinGalois.FA.regular_power_series_setup_holds : ArtinGalois.FA.TwistedTraceHypothesesSpecialPrime := by
  intro p _ O _ _ _ _ _ _ m f _ q _ hI hs
  have : Fact (RingHom.ker (ArtinGalois.FA.diag O m f) ≤ q) := ⟨hI⟩
  have hB := localizedBaseQuotient_regular O m f q hs
  refine ⟨isRegularLocalRing_BB O m f q hs, hB, IsRegularLocalRing.isDomain _, localizedBaseQuotient_charZero O m f q,
    ⟨completedShift O m f q, completedShift_spec O m f q, fun γ hγ => completedShift_unique O m f q γ hγ⟩,
    fun i => ⟨LocalizedQuotientDerivation O m f q i, DB_mk_toB_of_diag_eq_pderiv O m f q i, fun D hD => eq_DB_of_compatible_pderiv O m f q i D hD⟩⟩
