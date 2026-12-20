/-
  Aleph/Exhaustion/Spectrum.lean
  Ledger IDs: E05 (Minkowski addition of exhaustion spectra),
  E06 (additivity of minimum and maximum exhaustion depths).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Exhaustion

/-- Exhaustion spectrum: predicate of complete discharge trace lengths. -/
abbrev Spectrum : Type := Nat → Prop

/-- Minkowski sum of two spectra (corresponding to independent disjoint union). -/
def minkowski (U V : Spectrum) : Spectrum :=
  fun n => ∃ u v : Nat, U u ∧ V v ∧ u + v = n

def IsMin (U : Spectrum) (m : Nat) : Prop := U m ∧ ∀ u : Nat, U u → m ≤ u
def IsMax (U : Spectrum) (M : Nat) : Prop := U M ∧ ∀ u : Nat, U u → u ≤ M

theorem isMin_unique {U : Spectrum} {m m' : Nat} (h : IsMin U m) (h' : IsMin U m') :
    m = m' :=
  Nat.le_antisymm (h.2 m' h'.1) (h'.2 m h.1)

theorem isMax_unique {U : Spectrum} {M M' : Nat} (h : IsMax U M) (h' : IsMax U M') :
    M = M' :=
  Nat.le_antisymm (h'.2 M h.1) (h.2 M' h'.1)

/-- E05/E06: Minimum exhaustion depth is additive under Minkowski sum. -/
theorem isMin_minkowski {U V : Spectrum} {m n : Nat} (hm : IsMin U m) (hn : IsMin V n) :
    IsMin (minkowski U V) (m + n) := by
  constructor
  · exact ⟨m, n, hm.1, hn.1, rfl⟩
  · rintro k ⟨u, v, hu, hv, rfl⟩
    exact Nat.add_le_add (hm.2 u hu) (hn.2 v hv)

/-- E05/E06: Maximum exhaustion depth is additive under Minkowski sum. -/
theorem isMax_minkowski {U V : Spectrum} {M N : Nat} (hM : IsMax U M) (hN : IsMax V N) :
    IsMax (minkowski U V) (M + N) := by
  constructor
  · exact ⟨M, N, hM.1, hN.1, rfl⟩
  · rintro k ⟨u, v, hu, hv, rfl⟩
    exact Nat.add_le_add (hM.2 u hu) (hN.2 v hv)

/-- E05: Minkowski sum is associative. -/
theorem minkowski_assoc (U V W : Spectrum) :
    minkowski (minkowski U V) W = minkowski U (minkowski V W) := by
  funext n
  apply propext
  constructor
  · rintro ⟨uv, w, ⟨u, v, hu, hv, rfl⟩, hw, rfl⟩
    exact ⟨u, v + w, hu, ⟨v, w, hv, hw, rfl⟩, by omega⟩
  · rintro ⟨u, vw, hu, ⟨v, w, hv, hw, rfl⟩, rfl⟩
    exact ⟨u + v, w, ⟨u, v, hu, hv, rfl⟩, hw, by omega⟩

end Aleph.Exhaustion
