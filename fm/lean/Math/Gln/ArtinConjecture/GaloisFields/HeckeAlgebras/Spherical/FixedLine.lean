import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter

noncomputable section

theorem ArtinGalois.CuspidalOccurrence.sphLine_holds : ArtinGalois.CuspidalOccurrence.SphLine := by
  unfold ArtinGalois.CuspidalOccurrence.SphLine
  intro B D f hn w a σ hsph ha hl
  obtain ⟨n, h0, φ, hc⟩ := f
  dsimp only at hn hsph ha hl
  subst hn
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down D.K ⟨_, h0, φ, hc⟩
  exact ArtinGaloisProofs.FlathLocalFixedLines.line_link h0 hl hL ha
