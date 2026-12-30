import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.LocalBound
set_option autoImplicit false
namespace ArtinGalois.GaussianLocalMoments

theorem towerCauchySchwarzOfLocalSystems_holds : ArtinGalois.GaussianLocalMoments.TowerCauchySchwarzOfLocalSystems := by
  intro hLoc hAs hPl
  unfold TowerCauchySchwarzBound
  intro k k' L K _ _ _ _ hS T c
  obtain ⟨N₀, h⟩ := hLoc k k' L K hS T c
  exact ⟨N₀, fun Tw n gc D hB hN hN0 hp _ => hAs _ _ c (hPl k) hp (h Tw n gc D hB hN hN0 hp)⟩

end ArtinGalois.GaussianLocalMoments
