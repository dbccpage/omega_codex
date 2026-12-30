import Gln.ArtinConjecture.GaloisFields.LFunctions.ConvexityBound.BorelCaratheodory
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.GoodTower
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.PolynomialBound
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a12_s3a

theorem conv : ArtinGaloisProofs.a12_s3a.Conv := by
  intro θ B B' L₀ hθ hθ2
  obtain ⟨C, hC⟩ := conv_main θ B B' L₀ hθ hθ2
  refine ⟨C, fun e he => ?_⟩
  obtain ⟨K, hK⟩ := hC e he
  exact ⟨K, fun Q f hQ han hbd hnz hrt => hK Q f ⟨hQ, han, hbd, hnz, hrt⟩⟩

end ArtinGaloisProofs.a12_s3a

theorem ArtinGalois.BaseChangeLemmaOfInputs.convexity_bound_holds : ArtinGalois.BaseChangeLemmaOfInputs.NS3a :=
  ArtinGaloisProofs.a12_s3a.asai_series_bound_of_pieces ArtinGaloisProofs.a12_s3a.condGe ArtinGaloisProofs.a12_s3a.goodTower ArtinGaloisProofs.a12_s3a.towInd ArtinGaloisProofs.a12_s3a.poly
    ArtinGaloisProofs.a12_s3a.right ArtinGaloisProofs.a12_s3a.nz ArtinGaloisProofs.a12_s3a.conv
