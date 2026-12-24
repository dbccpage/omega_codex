/-
Paper-local aggregate defect bounds.

This package has no `LggrIDecomposition` or `LggrISignedBalance`.
`E11_ngd_bounded_by_local_pass_count` proves only that the NGD count is at
most the local-pass count. The declarations below are the sharp bounds
retained by the triple `(n, passLocal, passGlobal)`, together with an
explicit four-count contingency table that attains each feasible NGD count.

`passLocal` is the manuscript's `l`. `passGlobal` is `g`. The binder name
`local` is not available: it is a Lean keyword.

AuthorityEffect: None.
No new axioms. No Mathlib.
-/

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

theorem bounds_attained_at_100_80_80 :
    let low := contingencyAt 100 80 80 0
    let high := contingencyAt 100 80 80 20
    low.joint = 80 ∧ low.ngd = 0 ∧ low.pgd = 0 ∧ low.reject = 20 ∧
      low.ngd + low.pgd = 0 ∧
      high.joint = 60 ∧ high.ngd = 20 ∧ high.pgd = 20 ∧ high.reject = 0 ∧
      high.ngd + high.pgd = 40 := by
  decide

#print axioms ngd_bounds
#print axioms egd_bounds
#print axioms contingencyAt_margins
#print axioms bounds_attained_at_100_80_80
