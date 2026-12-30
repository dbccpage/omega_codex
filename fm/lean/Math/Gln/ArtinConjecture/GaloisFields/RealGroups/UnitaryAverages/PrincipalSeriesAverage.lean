import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.AveragedVector
import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.FiniteAverage
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ArtinGalois.EllipticWhittakerLocal.unitaryAverageSupportedOnGLClaim_holds : ArtinGalois.EllipticWhittakerLocal.UnitaryAverageSupportedOnGLClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.UnitaryAverageSupportedOnGLClaim ArtinGalois.EllipticWhittakerLocal.UnitaryAverageKFiniteSupportedOnGL
  intro N l ν α v _ _ hL _ hα hv hsm hv0
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.a5x_avg2.poly_mem_pow hα
  refine ⟨ArtinGaloisProofs.a5x_avg2.principalSeries_unitaryAverage l ν α v hv,
    ArtinGaloisProofs.a5x_avg2.unitaryFinite_average ν hL α v hα hsm.continuousOn hv0, ?_⟩
  exact ArtinGaloisProofs.a5x_avg2.smooth_avg ν α (by exact ArtinGaloisProofs.a5x_avg2.cont_of_mem hd) v hsm
