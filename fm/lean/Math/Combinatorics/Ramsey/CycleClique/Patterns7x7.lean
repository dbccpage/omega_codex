import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates002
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

noncomputable def patterns_7_7_0 : List (List (List ℕ)) := [[[],[],[],[],[],[],[]]]

theorem patterns_7_7_0_verified : ∀ D ∈ patterns_7_7_0, PatternVerified 7 7 D := by

  simp only [patterns_7_7_0, List.forall_mem_cons]

  exact ⟨⟨certificate_46, certificate_46_valid⟩, (by simp)⟩

noncomputable def patterns_7_7 : List (List (List ℕ)) := patterns_7_7_0 ++ ([])

theorem patterns_7_7_verified : ∀ D ∈ patterns_7_7, PatternVerified 7 7 D := by

  simp only [patterns_7_7, List.forall_mem_append]

  exact ⟨patterns_7_7_0_verified, by simp⟩

theorem patterns_7_7_coverage : patternChoices 7 0 [] = patterns_7_7 := by decide +kernel

theorem finite_patterns_7_7 : ∀ D ∈ patternChoices 7 (7-7) [], PatternVerified 7 7 D := by

  rw [patterns_7_7_coverage]

  exact patterns_7_7_verified

end CycleClique

end OAI
