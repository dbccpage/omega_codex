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

noncomputable def patterns_6_5_0 : List (List (List ℕ)) := [[[],[],[],[],[]],[[],[],[],[1]]]

theorem patterns_6_5_0_verified : ∀ D ∈ patterns_6_5_0, PatternVerified 6 5 D := by

  simp only [patterns_6_5_0, List.forall_mem_cons]

  exact ⟨⟨certificate_18, certificate_18_valid⟩, ⟨⟨certificate_19, certificate_19_valid⟩, (by simp)⟩⟩

noncomputable def patterns_6_5 : List (List (List ℕ)) := patterns_6_5_0 ++ ([])

theorem patterns_6_5_verified : ∀ D ∈ patterns_6_5, PatternVerified 6 5 D := by

  simp only [patterns_6_5, List.forall_mem_append]

  exact ⟨patterns_6_5_0_verified, by simp⟩

theorem patterns_6_5_coverage : patternChoices 5 1 [] = patterns_6_5 := by decide +kernel

theorem finite_patterns_6_5 : ∀ D ∈ patternChoices 5 (6-5) [], PatternVerified 6 5 D := by

  rw [patterns_6_5_coverage]

  exact patterns_6_5_verified

end CycleClique

end OAI
