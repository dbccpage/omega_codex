/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedSeventhEighth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Seventh and eighth seeds, on counted carriers

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Seventh sources:
`lean4/Seventh/State.lean`, `lean4/Seventh/Step.lean`, `lean4/Seventh/Cost.lean`,
`lean4/Seventh/Reach.lean`, `lean4/Seventh/Compare.lean`, `lean4/Seventh/Rename.lean`.

Eighth sources:
`lean4/Eighth/State.lean`, `lean4/Eighth/Step.lean`, `lean4/Eighth/Cost.lean`,
`lean4/Eighth/Reach.lean`, `lean4/Eighth/Compare.lean`, `lean4/Eighth/Rename.lean`.
The eighth cost, which reads the name bit and the r-atom counts, is not this seventh.

Seventh task: reach `n` terms and `m` assertions from the empty state.
Seventh comparison class: add a term, add an assertion, remove an assertion, identify two terms.
Seventh cost measure: the number of changes. On an empty state, or a state that already has a term, the minimum is `n + m`.

Eighth task: factor the named cost through the r-part, and block a zero name from reaching a positive name.
Eighth comparison class: counted r-loops, r-arbs, other r-atoms, and s-atoms, together with a name bit `b`.
Eighth cost measure: `size + 2 * lost`, where `lost` reads only `b`, the loop count, and the arb count.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedSeventhEighth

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

theorem apply_n_pos {s t : St} {k : Kind} (h : apply s k = some t) (hn : 0 < s.n) : 0 < t.n := by
  cases k with
  | addTerm =>
    have ht : ⟨s.n + 1, s.m⟩ = t := by simpa [apply] using h
    rw [← ht]
    change 0 < s.n + 1
    omega
  | addAssertion =>
    by_cases h0 : 0 < s.n
    · have ht : ⟨s.n, s.m + 1⟩ = t := by simpa [apply, h0] using h
      rw [← ht]
      exact hn
    · simp [apply, h0] at h
  | remove =>
    by_cases hm : 0 < s.m
    · have ht : ⟨s.n, s.m - 1⟩ = t := by simpa [apply, hm] using h
      rw [← ht]
      exact hn
    · simp [apply, hm] at h
  | identify =>
    by_cases h1 : 1 < s.n
    · have ht : ⟨s.n - 1, s.m⟩ = t := by simpa [apply, h1] using h
      rw [← ht]
      change 0 < s.n - 1
      omega
    · simp [apply, h1] at h

theorem n_pos_run {s t : St} (ks : List Kind) (h : run s ks = some t) (hn : 0 < s.n) : 0 < t.n := by
  induction ks generalizing s t with
  | nil =>
    simp [run] at h
    cases h
    exact hn
  | cons k ks ih =>
    simp [run] at h
    cases hApp : apply s k with
    | none => simp [hApp] at h
    | some u =>
      simp [hApp] at h
      exact ih h (apply_n_pos hApp hn)

/-- The one-term state is reachable from empty, and empty is not reachable back from it. -/
theorem reach7_iff :
    (∃ ks, run empty ks = some ⟨1, 0⟩) ∧ ∀ ks, run ⟨1, 0⟩ ks ≠ some empty := by
  refine ⟨⟨termAdds 1, ?_⟩, ?_⟩
  · simpa [empty] using run_terms 0 1
  · intro ks h
    have hn : 0 < (⟨1, 0⟩ : St).n := by decide
    have hpos := n_pos_run ks h hn
    simp [empty] at hpos

/-- One seventh change costs 1. The sixth potential on that state costs 5. -/
def sixthPotential (size lost : Nat) : Nat := size + 2 * lost

theorem sixth_cost_fails7 :
    (⟨1, 0⟩ : St).size = 1 ∧ sixthPotential 1 2 = 5 ∧ (⟨1, 0⟩ : St).size ≠ sixthPotential 1 2 := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! Eighth carrier. `lost` ignores s-atoms, so the cost splits. -/

structure E8 where
  n : Nat
  b : Nat
  loop : Nat
  arb : Nat
  otherR : Nat
  sCount : Nat
  deriving DecidableEq, Repr

def E8.size (g : E8) : Nat := g.n + g.loop + g.arb + g.otherR + g.sCount

def cap1 (c : Nat) : Nat := if c = 0 then 0 else 1

def lostA (g : E8) : Nat :=
  if g.b = 0 then 2 - cap1 g.loop else if g.arb = 0 then 1 else 0

def costA (g : E8) : Nat := g.size + 2 * lostA g

def sTotal (g : E8) : Nat := g.sCount

def rPart (g : E8) : E8 := { g with sCount := 0 }

def givenA : E8 := ⟨2, 1, 0, 1, 0, 0⟩

def merged : E8 := ⟨2, 0, 0, 0, 0, 0⟩

def apart : E8 := ⟨2, 1, 0, 1, 0, 0⟩

theorem costA_eq_r_part (g : E8) : costA g = costA (rPart g) + sTotal g := by
  simp only [costA, sTotal]
  have hL : lostA (rPart g) = lostA g := rfl
  rw [hL]
  simp only [E8.size, rPart]
  omega

theorem criterion_survives (g : E8) :
    lostA g = lostA (rPart g) ∧ costA g = costA (rPart g) + sTotal g :=
  ⟨rfl, costA_eq_r_part g⟩

theorem state_home (g : E8) :
    (rPart g).n = g.n ∧ (rPart g).b = g.b ∧ (rPart g).loop = g.loop ∧
      (rPart g).arb = g.arb ∧ sTotal (rPart g) = 0 := by
  simp [rPart, sTotal]

theorem costA_givenA : costA givenA = 3 ∧ lostA givenA = 0 := by
  refine ⟨rfl, rfl⟩

def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else if w = v then u else w

theorem glue_merge : glue 2 0 1 1 = 0 := by
  simp [glue]

theorem glue_keep : glue 3 0 2 1 = 1 := by
  simp [glue]

theorem glue_zero (n : Nat) (hn : 1 < n) : glue n 0 1 0 = 0 := by
  have hne : (0 : Nat) ≠ 1 := by decide
  have hlast : (0 : Nat) ≠ n - 1 := by omega
  simp [glue, hne, hlast]

/-- A rename that glues a zero name, with at least two terms, keeps the cost. -/
theorem costA_rename8 (g : E8) (hb : g.b = 0) (hn : 1 < g.n) :
    costA { g with b := glue g.n 0 1 g.b } = costA g := by
  have hglue : glue g.n 0 1 g.b = 0 := by
    rw [hb]
    exact glue_zero g.n hn
  cases g with
  | mk n b loop arb otherR sCount =>
    have hb' : b = 0 := hb
    have hg0 : glue n 0 1 0 = 0 := by simpa [hb'] using hglue
    simp [costA, E8.size, lostA, cap1, hb', hg0]

inductive K8 where
  | addTerm
  | addS
  | addLoop
  | addArb
  | addOther
  | removeS
  | removeLoop
  | removeArb
  | removeOther
  | identify
  deriving DecidableEq, Repr

def apply8 (g : E8) : K8 → Option E8
  | .addTerm => some { g with n := g.n + 1 }
  | .addS => some { g with sCount := g.sCount + 1 }
  | .addLoop => some { g with loop := g.loop + 1 }
  | .addArb => some { g with arb := g.arb + 1 }
  | .addOther => some { g with otherR := g.otherR + 1 }
  | .removeS => if 0 < g.sCount then some { g with sCount := g.sCount - 1 } else none
  | .removeLoop => if 0 < g.loop then some { g with loop := g.loop - 1 } else none
  | .removeArb => if 0 < g.arb then some { g with arb := g.arb - 1 } else none
  | .removeOther => if 0 < g.otherR then some { g with otherR := g.otherR - 1 } else none
  | .identify =>
      if 1 < g.n then some { g with n := g.n - 1, b := if g.b = 0 then 0 else g.b } else none

def run8 (s : E8) : List K8 → Option E8
  | [] => some s
  | k :: ks =>
    match apply8 s k with
    | none => none
    | some t => run8 t ks

theorem apply8_b_zero {g t : E8} {k : K8} (h : apply8 g k = some t) (hb : g.b = 0) : t.b = 0 := by
  cases k with
  | addTerm =>
    have ht : { g with n := g.n + 1 } = t := by simpa [apply8] using h
    rw [← ht]; simp [hb]
  | addS =>
    have ht : { g with sCount := g.sCount + 1 } = t := by simpa [apply8] using h
    rw [← ht]; simp [hb]
  | addLoop =>
    have ht : { g with loop := g.loop + 1 } = t := by simpa [apply8] using h
    rw [← ht]; simp [hb]
  | addArb =>
    have ht : { g with arb := g.arb + 1 } = t := by simpa [apply8] using h
    rw [← ht]; simp [hb]
  | addOther =>
    have ht : { g with otherR := g.otherR + 1 } = t := by simpa [apply8] using h
    rw [← ht]; simp [hb]
  | removeS =>
    by_cases hs : 0 < g.sCount
    · have ht : { g with sCount := g.sCount - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]; simp [hb]
    · simp [apply8, hs] at h
  | removeLoop =>
    by_cases hs : 0 < g.loop
    · have ht : { g with loop := g.loop - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]; simp [hb]
    · simp [apply8, hs] at h
  | removeArb =>
    by_cases hs : 0 < g.arb
    · have ht : { g with arb := g.arb - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]; simp [hb]
    · simp [apply8, hs] at h
  | removeOther =>
    by_cases hs : 0 < g.otherR
    · have ht : { g with otherR := g.otherR - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]; simp [hb]
    · simp [apply8, hs] at h
  | identify =>
    by_cases hn : 1 < g.n
    · have ht : { g with n := g.n - 1, b := if g.b = 0 then 0 else g.b } = t := by
        simpa [apply8, hn] using h
      rw [← ht]; simp [hb]
    · simp [apply8, hn] at h

theorem run8_b_zero {s t : E8} (ks : List K8) (h : run8 s ks = some t) (hb : s.b = 0) : t.b = 0 := by
  induction ks generalizing s t with
  | nil =>
    simp [run8] at h
    cases h
    exact hb
  | cons k ks ih =>
    simp [run8] at h
    cases hApp : apply8 s k with
    | none => simp [hApp] at h
    | some u =>
      simp [hApp] at h
      exact ih h (apply8_b_zero hApp hb)

def namesAllow (g h : E8) : Prop := g.b ≠ 0 ∨ h.b = 0

/-- A reached state obeys the name criterion: a zero name never becomes positive. -/
theorem reach8_iff_names (g h : E8) (ks : List K8) (hr : run8 g ks = some h) : namesAllow g h := by
  by_cases hb : g.b = 0
  · exact Or.inr (run8_b_zero ks hr hb)
  · exact Or.inl hb

theorem merged_never_apart (ks : List K8) : run8 merged ks ≠ some apart := by
  intro h
  have hb := run8_b_zero ks h rfl
  simp [apart] at hb

theorem s_step {g t : E8} {k : K8} (h : apply8 g k = some t) : t.sCount ≤ g.sCount + 1 := by
  cases k with
  | addTerm =>
    have ht : { g with n := g.n + 1 } = t := by simpa [apply8] using h
    rw [← ht]
    show g.sCount ≤ g.sCount + 1
    exact Nat.le_add_right _ _
  | addS =>
    have ht : { g with sCount := g.sCount + 1 } = t := by simpa [apply8] using h
    rw [← ht]
    show g.sCount + 1 ≤ g.sCount + 1
    exact Nat.le_refl _
  | addLoop =>
    have ht : { g with loop := g.loop + 1 } = t := by simpa [apply8] using h
    rw [← ht]
    show g.sCount ≤ g.sCount + 1
    exact Nat.le_add_right _ _
  | addArb =>
    have ht : { g with arb := g.arb + 1 } = t := by simpa [apply8] using h
    rw [← ht]
    show g.sCount ≤ g.sCount + 1
    exact Nat.le_add_right _ _
  | addOther =>
    have ht : { g with otherR := g.otherR + 1 } = t := by simpa [apply8] using h
    rw [← ht]
    show g.sCount ≤ g.sCount + 1
    exact Nat.le_add_right _ _
  | removeS =>
    by_cases hs : 0 < g.sCount
    · have ht : { g with sCount := g.sCount - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]
      show g.sCount - 1 ≤ g.sCount + 1
      omega
    · simp [apply8, hs] at h
  | removeLoop =>
    by_cases hs : 0 < g.loop
    · have ht : { g with loop := g.loop - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount + 1
      exact Nat.le_add_right _ _
    · simp [apply8, hs] at h
  | removeArb =>
    by_cases hs : 0 < g.arb
    · have ht : { g with arb := g.arb - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount + 1
      exact Nat.le_add_right _ _
    · simp [apply8, hs] at h
  | removeOther =>
    by_cases hs : 0 < g.otherR
    · have ht : { g with otherR := g.otherR - 1 } = t := by simpa [apply8, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount + 1
      exact Nat.le_add_right _ _
    · simp [apply8, hs] at h
  | identify =>
    by_cases hn : 1 < g.n
    · have ht : { g with n := g.n - 1, b := if g.b = 0 then 0 else g.b } = t := by
        simpa [apply8, hn] using h
      rw [← ht]
      show g.sCount ≤ g.sCount + 1
      exact Nat.le_add_right _ _
    · simp [apply8, hn] at h

theorem s_le {s t : E8} (ks : List K8) (h : run8 s ks = some t) : t.sCount ≤ s.sCount + ks.length := by
  induction ks generalizing s t with
  | nil =>
    simp [run8] at h
    cases h
    omega
  | cons k ks ih =>
    simp [run8] at h
    cases hApp : apply8 s k with
    | none => simp [hApp] at h
    | some u =>
      simp [hApp] at h
      have hs := s_step hApp
      have ih' := ih h
      have hlen : (k :: ks).length = ks.length + 1 := rfl
      rw [hlen]
      omega

/-- Gaining `k` s-atoms from `givenA` takes at least `k` changes. -/
theorem fewest_changes8_lower (k : Nat) (ks : List K8)
    (h : run8 givenA ks = some { givenA with sCount := k }) : k ≤ ks.length := by
  have hs := s_le ks h
  simp [givenA] at hs
  exact hs

inductive KR where
  | addTerm
  | addLoop
  | addArb
  | addOther
  | removeS
  | removeLoop
  | removeArb
  | removeOther
  | identify
  deriving DecidableEq, Repr

def applyR (g : E8) : KR → Option E8
  | .addTerm => some { g with n := g.n + 1 }
  | .addLoop => some { g with loop := g.loop + 1 }
  | .addArb => some { g with arb := g.arb + 1 }
  | .addOther => some { g with otherR := g.otherR + 1 }
  | .removeS => if 0 < g.sCount then some { g with sCount := g.sCount - 1 } else none
  | .removeLoop => if 0 < g.loop then some { g with loop := g.loop - 1 } else none
  | .removeArb => if 0 < g.arb then some { g with arb := g.arb - 1 } else none
  | .removeOther => if 0 < g.otherR then some { g with otherR := g.otherR - 1 } else none
  | .identify =>
      if 1 < g.n then some { g with n := g.n - 1, b := if g.b = 0 then 0 else g.b } else none

def runR (s : E8) : List KR → Option E8
  | [] => some s
  | k :: ks =>
    match applyR s k with
    | none => none
    | some t => runR t ks

theorem applyR_s {g t : E8} {k : KR} (h : applyR g k = some t) : t.sCount ≤ g.sCount := by
  cases k with
  | addTerm =>
    have ht : { g with n := g.n + 1 } = t := by simpa [applyR] using h
    rw [← ht]
    show g.sCount ≤ g.sCount
    exact Nat.le_refl _
  | addLoop =>
    have ht : { g with loop := g.loop + 1 } = t := by simpa [applyR] using h
    rw [← ht]
    show g.sCount ≤ g.sCount
    exact Nat.le_refl _
  | addArb =>
    have ht : { g with arb := g.arb + 1 } = t := by simpa [applyR] using h
    rw [← ht]
    show g.sCount ≤ g.sCount
    exact Nat.le_refl _
  | addOther =>
    have ht : { g with otherR := g.otherR + 1 } = t := by simpa [applyR] using h
    rw [← ht]
    show g.sCount ≤ g.sCount
    exact Nat.le_refl _
  | removeS =>
    by_cases hs : 0 < g.sCount
    · have ht : { g with sCount := g.sCount - 1 } = t := by simpa [applyR, hs] using h
      rw [← ht]
      show g.sCount - 1 ≤ g.sCount
      omega
    · simp [applyR, hs] at h
  | removeLoop =>
    by_cases hs : 0 < g.loop
    · have ht : { g with loop := g.loop - 1 } = t := by simpa [applyR, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount
      exact Nat.le_refl _
    · simp [applyR, hs] at h
  | removeArb =>
    by_cases hs : 0 < g.arb
    · have ht : { g with arb := g.arb - 1 } = t := by simpa [applyR, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount
      exact Nat.le_refl _
    · simp [applyR, hs] at h
  | removeOther =>
    by_cases hs : 0 < g.otherR
    · have ht : { g with otherR := g.otherR - 1 } = t := by simpa [applyR, hs] using h
      rw [← ht]
      show g.sCount ≤ g.sCount
      exact Nat.le_refl _
    · simp [applyR, hs] at h
  | identify =>
    by_cases hn : 1 < g.n
    · have ht : { g with n := g.n - 1, b := if g.b = 0 then 0 else g.b } = t := by
        simpa [applyR, hn] using h
      rw [← ht]
      show g.sCount ≤ g.sCount
      exact Nat.le_refl _
    · simp [applyR, hn] at h

theorem runR_s {s t : E8} (ks : List KR) (h : runR s ks = some t) : t.sCount ≤ s.sCount := by
  induction ks generalizing s t with
  | nil =>
    simp [runR] at h
    cases h
    omega
  | cons k ks ih =>
    simp [runR] at h
    cases hApp : applyR s k with
    | none => simp [hApp] at h
    | some u =>
      simp [hApp] at h
      have hs := applyR_s hApp
      have ih' := ih h
      omega

def withS : E8 := { givenA with sCount := 1 }

/-- An r-only run from `givenA` does not reach the state that added one s-atom. -/
theorem reach8_iff_r (ks : List KR) : runR givenA ks ≠ some withS := by
  intro h
  have hs := runR_s ks h
  simp [givenA, withS] at hs

inductive StepOn where
  | rChange
  | sStutter
  deriving DecidableEq, Repr

theorem StepOn.r_or_stutter (k : StepOn) : k = StepOn.rChange ∨ k = StepOn.sStutter := by
  cases k with
  | rChange => exact Or.inl rfl
  | sStutter => exact Or.inr rfl

end WitnessedDifference.H3SeedSeventhEighth
