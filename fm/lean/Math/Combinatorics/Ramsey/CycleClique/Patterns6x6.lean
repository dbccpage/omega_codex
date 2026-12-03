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

noncomputable def patterns_6_6_0 : List (List (List ℕ)) := [[[],[],[],[],[],[]]]

theorem patterns_6_6_0_verified : ∀ D ∈ patterns_6_6_0, PatternVerified 6 6 D := by

  simp only [patterns_6_6_0, List.forall_mem_cons]

  exact ⟨⟨certificate_20, certificate_20_valid⟩, (by simp)⟩

noncomputable def patterns_6_6 : List (List (List ℕ)) := patterns_6_6_0 ++ ([])

theorem patterns_6_6_verified : ∀ D ∈ patterns_6_6, PatternVerified 6 6 D := by

  simp only [patterns_6_6, List.forall_mem_append]

  exact ⟨patterns_6_6_0_verified, by simp⟩

theorem patterns_6_6_coverage : patternChoices 6 0 [] = patterns_6_6 := by decide +kernel

theorem finite_patterns_6_6 : ∀ D ∈ patternChoices 6 (6-6) [], PatternVerified 6 6 D := by

  rw [patterns_6_6_coverage]

  exact patterns_6_6_verified

end CycleClique

end OAI
