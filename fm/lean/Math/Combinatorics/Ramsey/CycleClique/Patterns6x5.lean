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
