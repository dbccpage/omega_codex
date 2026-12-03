import Mathlib
import Combinatorics.Chromatic.Walls.WallUnitNegative
import Combinatorics.Chromatic.Shuffle.RestrictionBGraded
import Combinatorics.Chromatic.Shuffle.SymbolInternalWeight
import Combinatorics.Chromatic.Shuffle.GradedShuffle
import Combinatorics.Chromatic.Walls.RootClosureFacts
import Combinatorics.Chromatic.Walls.MutationEventualIncoming
import Combinatorics.Chromatic.Walls.FiniteRefinementImport
import Combinatorics.Chromatic.Walls.GraphBlockPairing
import Combinatorics.Chromatic.Witness.ElementaryAlphabetRigidity

namespace OAI

section
namespace ElementaryPositivity.FiniteSearch
variable {n : ℕ} (G : NaturalUnitIntervalGraph n)

theorem exists_successful_table : ∃ t : Table n, Test G t :=
  exists_test G G.historyWitness

def selectedTable : Table n := Encodable.choose (exists_successful_table G)

theorem selectedTable_test : Test G (selectedTable G) :=
  Encodable.choose_spec (exists_successful_table G)

end ElementaryPositivity.FiniteSearch

def elementaryPositivityWitness (n : ℕ)
    (G : ElementaryPositivity.NaturalUnitIntervalGraph n) : G.PermutationWitness where
  theta σ := ElementaryPositivity.FiniteSearch.rowPartition
    (ElementaryPositivity.FiniteSearch.selectedTable G σ.val)
  expansion r := ElementaryPositivity.FiniteSearch.uniform_expansion_of_test
    G G.historyWitness _ (ElementaryPositivity.FiniteSearch.selectedTable_test G) r

theorem elementaryPositivityExpansion (n : ℕ)
    (G : ElementaryPositivity.NaturalUnitIntervalGraph n) (r : ℕ) :
    G.chromatic r =
      ∑ σ : {σ : Equiv.Perm (Fin n) // G.Nondescent σ},
        MvPolynomial.C (Polynomial.X ^ G.graphInversions σ.val) *
          MvPolynomial.esymmPart (Fin r) (Polynomial ℕ)
            ((elementaryPositivityWitness n G).theta σ) :=
  (elementaryPositivityWitness n G).expansion r

end

end OAI
