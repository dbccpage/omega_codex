import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
set_option autoImplicit false

namespace ArtinGaloisProofs.GammaFactorHolomorphy

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.Tf.XGamHol := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Tf.XGamHol ArtinGalois.AutomorphicHeckeAnalysis.Tf.GamHol
  intro hE _ k _ _ k' L K _ _ hS T gc hB Tw n π _ hr
  obtain ⟨-, A, K₁, J, h⟩ := hE k k' L K hS T gc hB ((ArtinGalois.PW.base T).rank π) Tw hr 0
  refine ⟨ArtinGalois.AsaiFamilyMasses.th ((ArtinGalois.PW.base T).rank π), ?_, (h π le_rfl).1⟩
  unfold ArtinGalois.AsaiFamilyMasses.th
  positivity

end ArtinGaloisProofs.GammaFactorHolomorphy

theorem ArtinGalois.AutomorphicHeckeAnalysis.Tf.xGamHol_holds : ArtinGalois.AutomorphicHeckeAnalysis.Tf.XGamHol := ArtinGaloisProofs.GammaFactorHolomorphy.main
