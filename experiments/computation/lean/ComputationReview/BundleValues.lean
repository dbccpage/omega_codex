import PairMarginals

namespace BundleValues

open PairMarginals

/-- Values in the order empty, second alone, first alone, both. -/
structure Values where
  empty : Int
  second : Int
  first : Int
  both : Int

def valueSum (v : Values) (t : Table) : Int :=
  v.empty * t.zz + v.second * t.zo + v.first * t.oz + v.both * t.oo

/-- The expectation numerator when a table has these row and column sums. -/
def fromReport (v : Values) (r : (Nat × Nat) × (Nat × Nat)) : Int :=
  v.empty * (r.1.1 + r.1.2 : Nat) +
    (v.first - v.empty) * r.1.2 + (v.second - v.empty) * r.2.2

theorem decomposition (v : Values) (t : Table) :
    valueSum v t = fromReport v (marginals t) +
      (v.empty + v.both - v.first - v.second) * t.oo := by
  simp only [valueSum, fromReport, marginals, Int.natCast_add, Int.mul_add, Int.add_mul, Int.sub_mul]
  omega

theorem determined_iff (v : Values) :
    (∀ t u : Table, marginals t = marginals u → valueSum v t = valueSum v u) ↔
      v.empty + v.both = v.first + v.second := by
  constructor
  · intro h
    have same := h ⟨1, 0, 0, 1⟩ ⟨0, 1, 1, 0⟩ rfl
    simp [valueSum] at same
    omega
  · intro eq t u same
    have zero : v.empty + v.both - v.first - v.second = 0 := by omega
    rw [decomposition v t, decomposition v u, zero, same]
    simp

theorem nonempty_count (d k : Nat) (hk : k ≤ d) :
    valueSum ⟨0, 1, 1, 1⟩ (coupling d k) = 2 * (d : Int) - k := by
  simp [valueSum, coupling]
  omega

end BundleValues
