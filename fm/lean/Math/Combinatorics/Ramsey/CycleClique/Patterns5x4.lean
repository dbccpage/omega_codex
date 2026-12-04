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

noncomputable def patterns_5_4_0 : List (List (List ℕ)) := [[[],[],[],[]],[[],[],[1]]]

theorem patterns_5_4_0_verified : ∀ D ∈ patterns_5_4_0, PatternVerified 5 4 D := by

  simp only [patterns_5_4_0, List.forall_mem_cons]

  exact ⟨⟨certificate_4, certificate_4_valid⟩, ⟨⟨certificate_5, certificate_5_valid⟩, (by simp)⟩⟩

noncomputable def patterns_5_4 : List (List (List ℕ)) := patterns_5_4_0 ++ ([])

theorem patterns_5_4_verified : ∀ D ∈ patterns_5_4, PatternVerified 5 4 D := by

  simp only [patterns_5_4, List.forall_mem_append]

  exact ⟨patterns_5_4_0_verified, by simp⟩

theorem patterns_5_4_coverage : patternChoices 4 1 [] = patterns_5_4 := by decide +kernel

theorem finite_patterns_5_4 : ∀ D ∈ patternChoices 4 (5-4) [], PatternVerified 5 4 D := by

  rw [patterns_5_4_coverage]

  exact patterns_5_4_verified

end CycleClique

end OAI
