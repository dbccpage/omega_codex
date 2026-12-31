import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.Alternatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Alternatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LocalTheoremFromWeights

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
variable {p : ℕ} [Fact p.Prime]

theorem ex_h2e_atEveryPrime (hT : CompleteCurveLocalTheoremFromWeightsAtEveryPrime p) : GlobalChiOnH2FromWeightsAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ⟨a1, a2, a3, a4, a5, a6⟩ h1 h2
  exact ((LocalTheoremFromWeights₂.localTheoremNonsplitExtension_holds₂_atEveryPrime p hp Γ E π g a b a1 a2 a3 a4 a5).2
    ((hT hp Γ E π g a b a1 a2 a3 a4 a5).1 ⟨a6, h1, h2⟩)).1

end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
