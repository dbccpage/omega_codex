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

noncomputable def patterns_6_3_0 : List (List (List ℕ)) := [[[],[],[]],[[],[1]],[[],[2]],[[],[3]],[[1,1]],[[1,2]]]

theorem patterns_6_3_0_verified : ∀ D ∈ patterns_6_3_0, PatternVerified 6 3 D := by

  simp only [patterns_6_3_0, List.forall_mem_cons]

  exact ⟨⟨certificate_7, certificate_7_valid⟩, ⟨⟨certificate_8, certificate_8_valid⟩, ⟨⟨certificate_9, certificate_9_valid⟩, ⟨⟨certificate_10, certificate_10_valid⟩, ⟨⟨certificate_11, certificate_11_valid⟩, ⟨⟨certificate_12, certificate_12_valid⟩, (by simp)⟩⟩⟩⟩⟩⟩

noncomputable def patterns_6_3 : List (List (List ℕ)) := patterns_6_3_0 ++ ([])

theorem patterns_6_3_verified : ∀ D ∈ patterns_6_3, PatternVerified 6 3 D := by

  simp only [patterns_6_3, List.forall_mem_append]

  exact ⟨patterns_6_3_0_verified, by simp⟩

theorem patterns_6_3_coverage : patternChoices 3 3 [] = patterns_6_3 := by decide +kernel

theorem finite_patterns_6_3 : ∀ D ∈ patternChoices 3 (6-3) [], PatternVerified 6 3 D := by

  rw [patterns_6_3_coverage]

  exact patterns_6_3_verified

end CycleClique

end OAI
