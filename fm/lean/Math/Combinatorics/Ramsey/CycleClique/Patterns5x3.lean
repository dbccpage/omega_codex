import Mathlib
import Combinatorics.Ramsey.CycleClique.BallPacking
import Combinatorics.Ramsey.CycleClique.CachedDecisions
import Combinatorics.Ramsey.CycleClique.CertificateDecisions
import Combinatorics.Ramsey.CycleClique.CertificateModel
import Combinatorics.Ramsey.CycleClique.Certificates001
import Combinatorics.Ramsey.CycleClique.CliqueBits
import Combinatorics.Ramsey.CycleClique.CompactDecisions
import Combinatorics.Ramsey.CycleClique.CompactLabels
import Combinatorics.Ramsey.CycleClique.EdgeBits
import Combinatorics.Ramsey.CycleClique.EdgeDecisions
import Combinatorics.Ramsey.CycleClique.FiniteGraphs
import Combinatorics.Ramsey.CycleClique.LabelDecisions
import Combinatorics.Ramsey.CycleClique.MatrixBits
import Combinatorics.Ramsey.CycleClique.PatternReduction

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
