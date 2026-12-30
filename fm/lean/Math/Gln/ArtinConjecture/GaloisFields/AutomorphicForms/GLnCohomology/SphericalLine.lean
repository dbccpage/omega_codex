import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IsotypicSpace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter

noncomputable section

theorem ArtinGalois.ZCoh.sphLineAll_holds : ArtinGalois.ZCoh.SphLineAll := by
  unfold ArtinGalois.ZCoh.SphLineAll ArtinGalois.ZCoh.SphLineL
  intro L f hn w a σ hsph ha hl
  obtain ⟨n, h0, φ, hc⟩ := f
  dsimp only at hn hsph ha hl
  subst hn
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down L.K ⟨_, h0, φ, hc⟩
  exact ArtinGaloisProofs.FlathLocalFixedLines.line_link h0 hl hL ha
