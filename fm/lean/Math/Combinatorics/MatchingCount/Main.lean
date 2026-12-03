import Mathlib
import combinatorics.matching_count.sampling.Sewn
import combinatorics.matching_count.sampling.FiniteSampler
import combinatorics.matching_count.sampling.FiniteSampler2
import combinatorics.matching_count.sampling.FiniteSampler3
import combinatorics.matching_count.sampling.FiniteSampler4
import combinatorics.matching_count.algorithm.GuardBudget
import combinatorics.matching_count.machines.ProgramComposition
import combinatorics.matching_count.graphs.Output
import combinatorics.matching_count.arithmetic.TreeDivision
import combinatorics.matching_count.machines.TreeLanguage
import combinatorics.matching_count.sampling.TreeUnitCorrect
import combinatorics.matching_count.tapes.RandomReservoir
import combinatorics.matching_count.complexity.PhysicalCost
import combinatorics.matching_count.probability.MainLaw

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
