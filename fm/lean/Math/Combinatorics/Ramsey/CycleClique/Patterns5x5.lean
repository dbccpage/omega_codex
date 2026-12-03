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

noncomputable def patterns_5_5_0 : List (List (List ℕ)) := [[[],[],[],[],[]]]

theorem patterns_5_5_0_verified : ∀ D ∈ patterns_5_5_0, PatternVerified 5 5 D := by

  simp only [patterns_5_5_0, List.forall_mem_cons]

  exact ⟨⟨certificate_6, certificate_6_valid⟩, (by simp)⟩

noncomputable def patterns_5_5 : List (List (List ℕ)) := patterns_5_5_0 ++ ([])

theorem patterns_5_5_verified : ∀ D ∈ patterns_5_5, PatternVerified 5 5 D := by

  simp only [patterns_5_5, List.forall_mem_append]

  exact ⟨patterns_5_5_0_verified, by simp⟩

theorem patterns_5_5_coverage : patternChoices 5 0 [] = patterns_5_5 := by decide +kernel

theorem finite_patterns_5_5 : ∀ D ∈ patternChoices 5 (5-5) [], PatternVerified 5 5 D := by

  rw [patterns_5_5_coverage]

  exact patterns_5_5_verified

end CycleClique

end OAI
