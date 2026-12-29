import Init

/-!
# Two edges sharing a section value

AuthorityEffect: None.

Each edge has its own boundary and each watcher omits one coordinate.
Agreement of the two boundary values is the term relating the defects.
-/

set_option autoImplicit false

namespace Aleph.MinusOne

theorem int_eq_zero_of_neg_natAbs_eq_zero (x : Int) (h : (-x).natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ =>
    cases h


structure CoupledSection where
  atX  : Int × Int
  atU1 : Int × Int
  atU2 : Int × Int

/-- The outward coboundaries on the two edges. -/
def coupledDefect (s : CoupledSection) : (Int × Int) × (Int × Int) :=
  ((s.atU1.1 - s.atX.1, s.atU1.2 - s.atX.2),
   (s.atU2.1 - s.atX.1, s.atU2.2 - s.atX.2))

def coupledQ1 (v : Int × Int) : Int := v.2
def coupledQ2 (v : Int × Int) : Int := v.1
def coupledJ1 (s : CoupledSection) : Nat := (coupledQ1 (coupledDefect s).1).natAbs
def coupledJ2 (s : CoupledSection) : Nat := (coupledQ2 (coupledDefect s).2).natAbs
def coupledI (s : CoupledSection) : Nat :=
  (coupledDefect s).1.1.natAbs + (coupledDefect s).1.2.natAbs +
  (coupledDefect s).2.1.natAbs + (coupledDefect s).2.2.natAbs

/-- Both per-edge kernels are nontrivial. With one shared boundary
value, the two watches together force both edge defects to vanish. -/
theorem coupled_two_edge_nontrivial_kernels_sound :
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ1 v = 0) ∧
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ2 v = 0) ∧
    (∀ s : CoupledSection, s.atU1 = s.atU2 → coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = s.atU1) := by
  refine ⟨⟨(1, 0), by decide, rfl⟩, ⟨(0, 1), by decide, rfl⟩, ?_⟩
  intro s boundary first second
  have firstCoord : s.atU2.1 = s.atX.1 := by
    change (s.atU2.1 - s.atX.1).natAbs = 0 at second
    omega
  have secondCoord : s.atU1.2 = s.atX.2 := by
    change (s.atU1.2 - s.atX.2).natAbs = 0 at first
    omega
  have shared : s.atX = s.atU1 :=
    Prod.ext (firstCoord.symm.trans (congrArg Prod.fst boundary).symm) secondCoord.symm
  have shared' : s.atX = s.atU2 := shared.trans boundary
  constructor
  · simp only [coupledI, coupledDefect, ← shared, ← shared', Int.sub_self]
    rfl
  · exact shared

/-- Independent boundary values permit both watches to vanish while the
sum of absolute defects stays positive. -/
theorem uncoupled_watches_can_miss :
    ∃ s : CoupledSection, s.atU1 ≠ s.atU2 ∧ coupledJ1 s = 0 ∧ coupledJ2 s = 0 ∧ coupledI s = 2 :=
  ⟨⟨(0, 0), (1, 0), (0, 1)⟩, by decide, rfl, rfl, rfl⟩

#print axioms int_eq_zero_of_neg_natAbs_eq_zero
#print axioms coupled_two_edge_nontrivial_kernels_sound
#print axioms uncoupled_watches_can_miss

end Aleph.MinusOne
