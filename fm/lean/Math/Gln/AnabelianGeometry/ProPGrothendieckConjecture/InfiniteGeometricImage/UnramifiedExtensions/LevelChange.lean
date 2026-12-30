import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.LevelChangeExistence

namespace ProPGrothendieck.SO.W
theorem kl_holds : FrameOfLevel NormalizesUnramifiedExtension := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ Γ hp ⟨K, Ω, _, _, _, _, _, A, _, π, pt, ov, cj, ij, k, h, ie⟩ P 𝓘 hP rf kp l α cr a f
  obtain ⟨R, G, _, _, _, _, _, m, j1, κ1, Γ1, o, ⟨π1, b1, b2, b3, b4, b5, b6⟩, c⟩ := kl_ex cj ij h ov k ie hp hP rf kp l α cr a f
  exact ⟨R, G, _, _, ‹_›, ‹_›, ‹_›, m, j1, κ1, Γ1, o, ⟨K, Ω, _, ‹_›, _, _, ‹_›, A, ‹_›, π1, pt, b4, b1, b2, b5, b3, b6⟩, c⟩
end ProPGrothendieck.SO.W
