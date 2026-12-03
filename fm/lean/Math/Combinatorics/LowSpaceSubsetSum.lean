import Combinatorics.LowSpaceSubsetSum.Search.BudgetDecisionRound
import Combinatorics.LowSpaceSubsetSum.Search.BudgetedParentFill
import Combinatorics.LowSpaceSubsetSum.Search.BudgetedParentReplay
import Combinatorics.LowSpaceSubsetSum.Main
import Combinatorics.LowSpaceSubsetSum.Streams.PrefixAccounting
import Combinatorics.LowSpaceSubsetSum.Streams.PrefixMachineRun
import Combinatorics.LowSpaceSubsetSum.Representation.RepresentationLifetime
import Combinatorics.LowSpaceSubsetSum.Counting.SignRandomization
import Combinatorics.LowSpaceSubsetSum.Search.StoppedGuardedDecision
import Combinatorics.LowSpaceSubsetSum.Storage.StoredNodeCells

/-! # Low-space worst-case Subset Sum

One-sided randomized decision with bounded sampling, counted preprocessing,
streamed representations, and all-outcome operation and writable-storage counts.
-/
