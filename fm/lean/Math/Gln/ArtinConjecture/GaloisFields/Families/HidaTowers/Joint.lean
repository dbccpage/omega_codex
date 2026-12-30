import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.ZV.jointTower_holds : ArtinGalois.ZV.SliceTowerReduction := by
  unfold ArtinGalois.ZV.SliceTowerReduction
  intro _ hB hF hP J D c A 𝔊 φ0 𝓕 a b Sl Bz h1 h2 h3 h4 h5
  obtain ⟨X, hX⟩ := hB J D c A 𝔊 φ0 𝓕 a b Sl Bz h1 h2 h3 h4 h5
  have hY := hF J D c A 𝔊 φ0 𝓕 a b Sl Bz h1 h2 h3 h4 h5 X hX
  obtain ⟨hP0, hP1⟩ := hP J D c A 𝔊 φ0 𝓕 a b Sl Bz h1 h2 h3 h4 h5 X hX
  choose Y hY using hY
  exact ⟨⟨X, hX, Y, hY, hP0, fun R g hg => hP1 R (Y R) (hY R) g hg⟩⟩
