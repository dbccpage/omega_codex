import Mathlib
import Combinatorics.MatchingCount.Sampling.Sewn
import Combinatorics.MatchingCount.Sampling.FiniteSampler
import Combinatorics.MatchingCount.Sampling.FiniteSampler2
import Combinatorics.MatchingCount.Sampling.FiniteSampler3
import Combinatorics.MatchingCount.Sampling.FiniteSampler4
import Combinatorics.MatchingCount.Algorithm.GuardBudget
import Combinatorics.MatchingCount.Machines.ProgramComposition
import Combinatorics.MatchingCount.Graphs.Output
import Combinatorics.MatchingCount.Arithmetic.TreeDivision
import Combinatorics.MatchingCount.Machines.TreeLanguage
import Combinatorics.MatchingCount.Sampling.TreeUnitCorrect
import Combinatorics.MatchingCount.Tapes.RandomReservoir
import Combinatorics.MatchingCount.Complexity.PhysicalCost
import Combinatorics.MatchingCount.Probability.MainLaw

namespace OAI

namespace MatchingFPRAS

theorem thm_main : MainStatement := by
  obtain ⟨C,d,hC,hbound⟩:=LiteralPhysical.mainTime_bound
  refine ⟨LiteralPhysical.mainProgram.machine,C,d,hC,?_⟩
  intro G ε δ he he1 hd _hd1
  dsimp only
  have hn:=hbound G ε δ he he1 hd.le
  obtain ⟨hp,hz⟩:=LiteralPhysical.mainProgram_outputs G ε δ he he1 hd.le
    (timeBound C d G ε δ) hn
  exact ⟨hp,hz,LiteralPhysical.mainProgram_success G ε δ he he1 hd
    (timeBound C d G ε δ) hn⟩
end MatchingFPRAS

end OAI
