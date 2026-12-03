import Mathlib
import Combinatorics.Ramsey.CycleClique.BallPacking
import Combinatorics.Ramsey.CycleClique.CachedDecisions
import Combinatorics.Ramsey.CycleClique.CertificateDecisions
import Combinatorics.Ramsey.CycleClique.CertificateModel
import Combinatorics.Ramsey.CycleClique.Certificates003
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

noncomputable def patterns_8_6_0 : List (List (List ℕ)) := [[[],[],[],[],[],[]],[[],[],[],[],[1]],[[],[],[],[],[2]],[[],[],[],[1,1]],[[],[],[1],[1]]]

theorem patterns_8_6_0_verified : ∀ D ∈ patterns_8_6_0, PatternVerified 8 6 D := by

  simp only [patterns_8_6_0, List.forall_mem_cons]

  exact ⟨⟨certificate_73, certificate_73_valid⟩, ⟨⟨certificate_74, certificate_74_valid⟩, ⟨⟨certificate_75, certificate_75_valid⟩, ⟨⟨certificate_76, certificate_76_valid⟩, ⟨⟨certificate_77, certificate_77_valid⟩, (by simp)⟩⟩⟩⟩⟩

noncomputable def patterns_8_6 : List (List (List ℕ)) := patterns_8_6_0 ++ ([])

theorem patterns_8_6_verified : ∀ D ∈ patterns_8_6, PatternVerified 8 6 D := by

  simp only [patterns_8_6, List.forall_mem_append]

  exact ⟨patterns_8_6_0_verified, by simp⟩

theorem patterns_8_6_coverage : patternChoices 6 2 [] = patterns_8_6 := by decide +kernel

theorem finite_patterns_8_6 : ∀ D ∈ patternChoices 6 (8-6) [], PatternVerified 8 6 D := by

  rw [patterns_8_6_coverage]

  exact patterns_8_6_verified

end CycleClique

end OAI
