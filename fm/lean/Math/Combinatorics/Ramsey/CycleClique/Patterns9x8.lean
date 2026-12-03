import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates005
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

noncomputable def patterns_9_8_0 : List (List (List ℕ)) := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[1]]]

theorem patterns_9_8_0_verified : ∀ D ∈ patterns_9_8_0, PatternVerified 9 8 D := by

  simp only [patterns_9_8_0, List.forall_mem_cons]

  exact ⟨⟨certificate_142, certificate_142_valid⟩, ⟨⟨certificate_143, certificate_143_valid⟩, (by simp)⟩⟩

noncomputable def patterns_9_8 : List (List (List ℕ)) := patterns_9_8_0 ++ ([])

theorem patterns_9_8_verified : ∀ D ∈ patterns_9_8, PatternVerified 9 8 D := by

  simp only [patterns_9_8, List.forall_mem_append]

  exact ⟨patterns_9_8_0_verified, by simp⟩

theorem patterns_9_8_coverage : patternChoices 8 1 [] = patterns_9_8 := by decide +kernel

theorem finite_patterns_9_8 : ∀ D ∈ patternChoices 8 (9-8) [], PatternVerified 9 8 D := by

  rw [patterns_9_8_coverage]

  exact patterns_9_8_verified

end CycleClique

end OAI
