import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Intertwining.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
namespace ArtinAllFields.Pat
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

theorem stageLevel : ∃ k, StageLevel p (n + 1) k :=
  ⟨_, Tm.stageLevel p _⟩

theorem stageSwap (a : ℕ) : ∃ b, StageSwap p (n + 1) a b := ⟨_, Cx.IntertwiningIntegral₃.main p n a⟩

end ArtinAllFields.Pat
