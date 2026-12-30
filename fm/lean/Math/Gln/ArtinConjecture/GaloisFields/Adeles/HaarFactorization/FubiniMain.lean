import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.Induction
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.generalLinearFubiniProduct_holds : ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.GeneralLinearFubiniProduct := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini.GeneralLinearFubiniProduct
  intro _ k _ _ g N
  have : (g.Z N).μ.IsHaarMeasure := (g.Z N).h
  obtain ⟨κ, μI, hb⟩ := ArtinGaloisProofs.GlobalFubiniFactorization.base (g.Z N).μ
  exact ⟨ArtinGaloisProofs.GlobalFubiniFactorization.μW N, fun w => ArtinGaloisProofs.GlobalFubiniFactorization.μW_spec w,
    fun E => ⟨κ, μI, fun F f hf => ArtinGaloisProofs.GlobalFubiniFactorization.main (g.Z N).μ κ μI hb E F f hf⟩⟩
