import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates001
import combinatorics.ramsey.cycle_clique.CliqueBits
import combinatorics.ramsey.cycle_clique.CompactDecisions
import combinatorics.ramsey.cycle_clique.CompactLabels
import combinatorics.ramsey.cycle_clique.EdgeBits
import combinatorics.ramsey.cycle_clique.EdgeDecisions
import combinatorics.ramsey.cycle_clique.FiniteGraphs
import combinatorics.ramsey.cycle_clique.LabelDecisions
import combinatorics.ramsey.cycle_clique.MatrixBits
import combinatorics.ramsey.cycle_clique.PatternReduction

namespace OAI

namespace CycleClique
open scoped SimpleGraph

noncomputable def patterns_5_3_0 : List (List (List ℕ)) := [[[],[],[]],[[],[1]],[[],[2]],[[1,1]]]

theorem patterns_5_3_0_verified : ∀ D ∈ patterns_5_3_0, PatternVerified 5 3 D := by

  simp only [patterns_5_3_0, List.forall_mem_cons]

  exact ⟨⟨certificate_0, certificate_0_valid⟩, ⟨⟨certificate_1, certificate_1_valid⟩, ⟨⟨certificate_2, certificate_2_valid⟩, ⟨⟨certificate_3, certificate_3_valid⟩, (by simp)⟩⟩⟩⟩

noncomputable def patterns_5_3 : List (List (List ℕ)) := patterns_5_3_0 ++ ([])

theorem patterns_5_3_verified : ∀ D ∈ patterns_5_3, PatternVerified 5 3 D := by

  simp only [patterns_5_3, List.forall_mem_append]

  exact ⟨patterns_5_3_0_verified, by simp⟩

theorem patterns_5_3_coverage : patternChoices 3 2 [] = patterns_5_3 := by decide +kernel

theorem finite_patterns_5_3 : ∀ D ∈ patternChoices 3 (5-3) [], PatternVerified 5 3 D := by

  rw [patterns_5_3_coverage]

  exact patterns_5_3_verified

end CycleClique

end OAI
