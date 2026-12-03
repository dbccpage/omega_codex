import Mathlib
import combinatorics.chromatic.walls.WallUnitNegative
import combinatorics.chromatic.shuffle.RestrictionBGraded
import combinatorics.chromatic.shuffle.SymbolInternalWeight
import combinatorics.chromatic.shuffle.GradedShuffle
import combinatorics.chromatic.walls.RootClosureFacts
import combinatorics.chromatic.walls.MutationEventualIncoming
import combinatorics.chromatic.walls.FiniteRefinementImport
import combinatorics.chromatic.walls.GraphBlockPairing
import combinatorics.chromatic.witness.ElementaryAlphabetRigidity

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
