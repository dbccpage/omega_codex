module


@[expose] public section

namespace LGGR.Contingency

structure DefectContingency where
  joint : Nat
  ngd : Nat
  pgd : Nat
  reject : Nat
deriving Repr

/-- Joint acceptance, NGD, PGD, and joint rejection for one NGD count.

`joint` is the number of traces with `L = 1` and `E_G = 1`.
`ngd` is local acceptance with global rejection.
`pgd` is local rejection with global acceptance.
`reject` is joint rejection.
-/
def contingencyAt (n passLocal passGlobal ngd : Nat) : DefectContingency where
  joint := passLocal - ngd
  ngd := ngd
  pgd := passGlobal - (passLocal - ngd)
  reject := n - passGlobal - ngd

theorem ngd_bounds
    (n passLocal passGlobal joint : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hjl : joint ≤ passLocal)
    (hjg : joint ≤ passGlobal)
    (hu : passLocal + passGlobal ≤ n + joint) :
    passLocal - passGlobal ≤ passLocal - joint ∧
    passLocal - joint ≤ min passLocal (n - passGlobal) := by
  have _ := hl
  have _ := hg
  have _ := hjl
  have _ := hjg
  have _ := hu
  refine ⟨?_, ?_⟩
  · omega
  · refine Nat.le_min.mpr ⟨?_, ?_⟩
    · omega
    · omega

theorem egd_bounds
    (n passLocal passGlobal joint : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hjl : joint ≤ passLocal)
    (hjg : joint ≤ passGlobal)
    (hu : passLocal + passGlobal ≤ n + joint) :
    passLocal - passGlobal ≤ (passLocal - joint) + (passGlobal - joint) ∧
    passGlobal - passLocal ≤ (passLocal - joint) + (passGlobal - joint) ∧
    (passLocal - joint) + (passGlobal - joint) ≤ passLocal + passGlobal ∧
    (passLocal - joint) + (passGlobal - joint) ≤
      (n - passLocal) + (n - passGlobal) := by
  have _ := hl
  have _ := hg
  have _ := hjl
  have _ := hjg
  have _ := hu
  omega

theorem contingencyAt_margins
    (n passLocal passGlobal ngd : Nat)
    (hl : passLocal ≤ n)
    (hg : passGlobal ≤ n)
    (hngd_local : ngd ≤ passLocal)
    (hngd_room : ngd ≤ n - passGlobal)
    (hngd_gap : passLocal - passGlobal ≤ ngd) :
    (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).ngd = passLocal ∧
      (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).pgd = passGlobal ∧
      (contingencyAt n passLocal passGlobal ngd).joint
        + (contingencyAt n passLocal passGlobal ngd).ngd
        + (contingencyAt n passLocal passGlobal ngd).pgd
        + (contingencyAt n passLocal passGlobal ngd).reject = n := by
  have _ := hl
  have _ := hg
  have _ := hngd_local
  have _ := hngd_room
  have _ := hngd_gap
  simp [contingencyAt]
  omega

/-- A realizable table must reproduce both margins and the sample size.
Truncated subtraction in `contingencyAt` alone does not ensure this. -/
def DefectContingency.hasMargins (t : DefectContingency) (n l g : Nat) : Prop :=
  t.joint + t.ngd = l ∧ t.joint + t.pgd = g ∧
    t.joint + t.ngd + t.pgd + t.reject = n

theorem ngd_feasible_iff (n l g k : Nat) (hl : l ≤ n) (hg : g ≤ n) :
    (∃ t : DefectContingency, t.hasMargins n l g ∧ t.ngd = k) ↔
      l - g ≤ k ∧ k ≤ min l (n - g) := by
  constructor
  · rintro ⟨t, ⟨hl', hg', hn⟩, hk⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨contingencyAt n l g k,
      contingencyAt_margins n l g k hl hg (by omega) (by omega) lo, rfl⟩

/-- Both extrema of NGD simultaneously realize the corresponding EGD
extrema. Natural subtraction here gives the positive part. -/
theorem sharp_defect_endpoints (n l g : Nat) (hl : l ≤ n) (hg : g ≤ n) :
    let low := contingencyAt n l g (l - g)
    let high := contingencyAt n l g (min l (n - g))
    low.hasMargins n l g ∧ high.hasMargins n l g ∧
      low.ngd + low.pgd = max (l - g) (g - l) ∧
      high.ngd + high.pgd = min (l + g) ((n - l) + (n - g)) := by
  dsimp [DefectContingency.hasMargins, contingencyAt]
  omega

/-- The EGD interval has a parity restriction. At fixed margins the sum
of the two off-diagonal cells changes by two for each unit shift of NGD. -/
theorem egd_parity (t : DefectContingency) (n l g : Nat)
    (h : t.hasMargins n l g) : (t.ngd + t.pgd) % 2 = (l + g) % 2 := by
  obtain ⟨hl, hg, _⟩ := h
  omega

theorem bounds_attained_at_100_80_80 :
    let low := contingencyAt 100 80 80 0
    let high := contingencyAt 100 80 80 20
    low.joint = 80 ∧ low.ngd = 0 ∧ low.pgd = 0 ∧ low.reject = 20 ∧
      low.ngd + low.pgd = 0 ∧
      high.joint = 60 ∧ high.ngd = 20 ∧ high.pgd = 20 ∧ high.reject = 0 ∧
      high.ngd + high.pgd = 40 := by
  decide

end LGGR.Contingency
