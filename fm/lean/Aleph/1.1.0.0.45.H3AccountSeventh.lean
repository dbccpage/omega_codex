/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountSeventh.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Seventh seed: fewest changes from nothing is the size

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/seventh/paper.md`, `lean4/Seventh/Cost.lean`
(`fewest_changes7`, `fewest_changes7_lower`, `Step7.size_step`).

Task: reach a counted state of `n` terms and `m` assertions from the empty state.
Comparison class: the four seventh changes (add a term, add an assertion,
remove an assertion, identify two terms).
Cost measure: the number of changes.
On a state that is empty or already has a term, the minimum is `n + m`.

This carrier is the seventh. It does not call the ninth's `part_fewest_changes`.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountSeventh

structure St where
  n : Nat
  m : Nat
  deriving DecidableEq, Repr

def St.size (s : St) : Nat := s.n + s.m

inductive Kind where
  | addTerm
  | addAssertion
  | remove
  | identify
  deriving DecidableEq, Repr

def apply (s : St) : Kind → Option St
  | .addTerm => some { s with n := s.n + 1 }
  | .addAssertion => if 0 < s.n then some { s with m := s.m + 1 } else none
  | .remove => if 0 < s.m then some { s with m := s.m - 1 } else none
  | .identify => if 1 < s.n then some { s with n := s.n - 1 } else none

def run (s : St) : List Kind → Option St
  | [] => some s
  | k :: ks =>
    match apply s k with
    | none => none
    | some t => run t ks

def empty : St := ⟨0, 0⟩

theorem size_apply {s t : St} {k : Kind} (h : apply s k = some t) :
    t.size = s.size + 1 ∨ s.size = t.size + 1 := by
  cases k with
  | addTerm =>
    have ht : ⟨s.n + 1, s.m⟩ = t := by simpa [apply] using h
    left
    rw [← ht]
    simp [St.size]
    omega
  | addAssertion =>
    by_cases hn : 0 < s.n
    · have ht : ⟨s.n, s.m + 1⟩ = t := by simpa [apply, hn] using h
      left
      rw [← ht]
      simp [St.size]
      omega
    · simp [apply, hn] at h
  | remove =>
    by_cases hm : 0 < s.m
    · have ht : ⟨s.n, s.m - 1⟩ = t := by simpa [apply, hm] using h
      right
      rw [← ht]
      simp [St.size]
      omega
    · simp [apply, hm] at h
  | identify =>
    by_cases hn : 1 < s.n
    · have ht : ⟨s.n - 1, s.m⟩ = t := by simpa [apply, hn] using h
      right
      rw [← ht]
      simp [St.size]
      omega
    · simp [apply, hn] at h

theorem size_le (s : St) (ks : List Kind) (t : St) (h : run s ks = some t) :
    t.size ≤ s.size + ks.length := by
  induction ks generalizing s t with
  | nil =>
    simp [run] at h
    cases h
    omega
  | cons k ks ih =>
    simp [run] at h
    cases hApp : apply s k with
    | none => simp [hApp] at h
    | some u =>
      simp [hApp] at h
      have hsize := size_apply hApp
      have ih' := ih u t h
      have hlen : (k :: ks).length = ks.length + 1 := rfl
      cases hsize with
      | inl e =>
        rw [e] at ih'
        rw [hlen]
        omega
      | inr e =>
        rw [hlen]
        have hbound : u.size + ks.length ≤ s.size + (ks.length + 1) := by
          rw [e]
          omega
        exact Nat.le_trans ih' hbound

theorem run_append (s : St) (xs ys : List Kind) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons k xs ih =>
    simp [run, ih]
    cases apply s k <;> simp

def termAdds : Nat → List Kind
  | 0 => []
  | n + 1 => Kind.addTerm :: termAdds n

def assertAdds : Nat → List Kind
  | 0 => []
  | m + 1 => Kind.addAssertion :: assertAdds m

theorem termAdds_length : ∀ n, (termAdds n).length = n
  | 0 => rfl
  | n + 1 => by simp [termAdds, termAdds_length n]

theorem assertAdds_length : ∀ m, (assertAdds m).length = m
  | 0 => rfl
  | m + 1 => by simp [assertAdds, assertAdds_length m]

theorem run_terms : ∀ (i n : Nat), run ⟨i, 0⟩ (termAdds n) = some ⟨i + n, 0⟩
  | _, 0 => by simp [termAdds, run]
  | i, n + 1 => by
    simp only [termAdds, run, apply]
    rw [run_terms (i + 1) n]
    have : (i + 1) + n = i + (n + 1) := by omega
    simp [this]

theorem run_asserts : ∀ (n start m : Nat), 0 < n →
    run ⟨n, start⟩ (assertAdds m) = some ⟨n, start + m⟩
  | _, _, 0, _ => by simp [assertAdds, run]
  | n, start, m + 1, hn => by
    have happ : apply ⟨n, start⟩ Kind.addAssertion = some ⟨n, start + 1⟩ := by
      simp [apply, hn]
    simp only [assertAdds, run, happ]
    rw [run_asserts n (start + 1) m hn]
    have : start + 1 + m = start + (m + 1) := by omega
    simp [this]

/-- Additions attain the size, and no seventh sequence is shorter. -/
theorem fewest_changes7 (n m : Nat) (h : m = 0 ∨ 0 < n) :
    (∃ ks, ks.length = n + m ∧ run empty ks = some ⟨n, m⟩) ∧
      ∀ ks, run empty ks = some ⟨n, m⟩ → n + m ≤ ks.length := by
  refine ⟨?_, ?_⟩
  · cases h with
    | inl hm =>
      subst hm
      exact ⟨termAdds n, termAdds_length n, by simpa [empty] using run_terms 0 n⟩
    | inr hn =>
      refine ⟨termAdds n ++ assertAdds m, ?_, ?_⟩
      · simp [termAdds_length, assertAdds_length]
      · simp [run_append, empty, run_terms, run_asserts, hn]
  · intro ks hk
    have hs := size_le empty ks ⟨n, m⟩ hk
    simpa [St.size, empty] using hs

end WitnessedDifference.H3AccountSeventh
