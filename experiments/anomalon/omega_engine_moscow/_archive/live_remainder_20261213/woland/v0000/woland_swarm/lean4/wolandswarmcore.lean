import Init

/-
WolandSwarmCore
AuthorityEffect: None
authorized_by: None

Terms for this module are the finite fixtures below.
A Receipt holds_on those Terms and supplies_terms for the same record.
-/

namespace WolandSwarmCore

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive AuthorizedBy where
  | none
  deriving DecidableEq, Repr

inductive TermId where
  | quotientFiber
  | carrierCollision
  | threeBitJoin
  | tagWidth
  | componentBound
  | improvementHorizon
  | lggrDefect
  deriving DecidableEq, Repr

structure Terms where
  id : TermId
  deriving DecidableEq, Repr

structure Receipt where
  holdsOn : Terms
  suppliesTerms : Terms
  authorized_by : AuthorizedBy
  authorityEffect : AuthorityEffect
  deriving DecidableEq, Repr

def holds_on (r : Receipt) (t : Terms) : Prop :=
  r.holdsOn = t ∧
    r.authorized_by = AuthorizedBy.none ∧
      r.authorityEffect = AuthorityEffect.none

def supplies_terms (r : Receipt) (t : Terms) : Prop :=
  r.suppliesTerms = t ∧
    r.authorized_by = AuthorizedBy.none ∧
      r.authorityEffect = AuthorityEffect.none

def coreReceipt (t : Terms) : Receipt where
  holdsOn := t
  suppliesTerms := t
  authorized_by := AuthorizedBy.none
  authorityEffect := AuthorityEffect.none

theorem core_receipt_on_terms (t : Terms) :
    holds_on (coreReceipt t) t ∧ supplies_terms (coreReceipt t) t := by
  constructor
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

def SameReport {X R : Type} (report : X → R) (x y : X) : Prop :=
  report x = report y

-- SW-01
theorem quotient_factorization_iff
    {X R Y : Type} (report : X → R) (readout : X → Y) :
    (∃ f : Quot (SameReport report) → Y,
      ∀ x, f (Quot.mk (SameReport report) x) = readout x) ↔
      (∀ x y, report x = report y → readout x = readout y) := by
  constructor
  · intro ⟨f, hf⟩ x y hxy
    have hsound : Quot.mk (SameReport report) x = Quot.mk (SameReport report) y :=
      Quot.sound hxy
    calc
      readout x = f (Quot.mk (SameReport report) x) := (hf x).symm
      _ = f (Quot.mk (SameReport report) y) := congrArg f hsound
      _ = readout y := hf y
  · intro constantOnFibers
    exact ⟨Quot.lift readout constantOnFibers, fun _ => rfl⟩

theorem collision_blocks_factorization
    {X R Y : Type} (report : X → R) (readout : X → Y)
    (x y : X) (same : report x = report y) (different : readout x ≠ readout y) :
    ¬ ∃ f : R → Y, ∀ z, f (report z) = readout z := by
  intro ⟨f, hf⟩
  exact different ((hf x).symm.trans ((congrArg f same).trans (hf y)))

def coordSum (v : Int × Int) : Int := v.1 + v.2

def vectorZero (v : Int × Int) : Bool :=
  (v.1 == 0) && (v.2 == 0)

-- SW-02
theorem coordinate_sum_collision :
    coordSum (0, 0) = coordSum (1, -1) ∧
      vectorZero (0, 0) ≠ vectorZero (1, -1) := by
  decide

theorem no_coordinate_sum_decoder :
    ¬ ∃ f : Int → Bool, ∀ z, f (coordSum z) = vectorZero z :=
  collision_blocks_factorization coordSum vectorZero (0, 0) (1, -1)
    coordinate_sum_collision.1 coordinate_sum_collision.2

def bit0 : Bool := false
def bit1 : Bool := true
def pair00 : Bool × Bool := (bit0, bit0)
def pair11 : Bool × Bool := (bit1, bit1)
def pair01 : Bool × Bool := (bit0, bit1)
def pair10 : Bool × Bool := (bit1, bit0)

def inPair (p x y : Bool × Bool) : Bool :=
  (p == x) || (p == y)

def abPair (p : Bool × Bool) : Bool := inPair p pair00 pair11
def bcPair (p : Bool × Bool) : Bool := inPair p pair00 pair11
def acNegPair (p : Bool × Bool) : Bool := inPair p pair01 pair10
def acPosPair (p : Bool × Bool) : Bool := inPair p pair00 pair11

def negJoin (a b c : Bool) : Bool :=
  abPair (a, b) && bcPair (b, c) && acNegPair (a, c)

def posJoin (a b c : Bool) : Bool :=
  abPair (a, b) && bcPair (b, c) && acPosPair (a, c)

def projectsBoth (coord : Bool × Bool → Bool) (p q : Bool × Bool) : Bool :=
  ((coord p == false) || (coord q == false)) &&
    ((coord p == true) || (coord q == true))

theorem overlap_projects_both_bits :
    projectsBoth Prod.fst pair00 pair11 = true ∧
      projectsBoth Prod.snd pair00 pair11 = true ∧
        projectsBoth Prod.fst pair01 pair10 = true ∧
          projectsBoth Prod.snd pair01 pair10 = true := by
  decide

-- SW-04
theorem three_bit_join_empty (a b c : Bool) : negJoin a b c = false := by
  cases a <;> cases b <;> cases c <;> decide

-- SW-04
theorem three_bit_positive_control (a b c : Bool) :
    posJoin a b c = true ↔
      (a = false ∧ b = false ∧ c = false) ∨
        (a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

inductive Cand where
  | a
  | b
  | c
  deriving DecidableEq, Repr

def coarseReport : Cand → Nat
  | .a => 0
  | .b => 0
  | .c => 1

def tagOf : Cand → Nat
  | .a => 0
  | .b => 1
  | .c => 0

def requiredAnswer : Cand → Nat
  | .a => 0
  | .b => 1
  | .c => 0

def decodeTag : Nat × Nat → Nat
  | (0, 0) => 0
  | (0, 1) => 1
  | _ => 0

def fiberChi0 : Nat := 2
def fiberChi1 : Nat := 1

theorem two_tags_separate :
    decodeTag (coarseReport .a, tagOf .a) = requiredAnswer .a ∧
      decodeTag (coarseReport .b, tagOf .b) = requiredAnswer .b ∧
        tagOf .c = tagOf .a ∧
          coarseReport .a = coarseReport .b ∧
            coarseReport .a ≠ coarseReport .c := by
  decide

theorem widest_fiber_below_sum :
    max fiberChi0 fiberChi1 = fiberChi0 ∧
      fiberChi0 + fiberChi1 = 3 ∧
        max fiberChi0 fiberChi1 < fiberChi0 + fiberChi1 := by
  decide

theorem shared_tag_same_pair
    (decode : Nat × Nat → Nat) (τ : Cand → Nat) (h : τ .a = τ .b) :
    decode (coarseReport .a, τ .a) = decode (coarseReport .b, τ .b) := by
  have hp : (coarseReport .a, τ .a) = (coarseReport .b, τ .b) := by
    apply Prod.ext
    · rfl
    · exact h
  exact congrArg decode hp

theorem two_values_below {k c0 c1 : Nat}
    (h0 : c0 < k) (h1 : c1 < k) (hne : c0 ≠ c1) : 2 ≤ k := by
  cases k with
  | zero =>
    exact (Nat.not_lt_zero c0 h0).elim
  | succ k =>
    cases k with
    | zero =>
      cases c0 with
      | zero =>
        cases c1 with
        | zero => exact (hne rfl).elim
        | succ c1 => exact (Nat.not_succ_le_zero c1 (Nat.le_of_lt_succ h1)).elim
      | succ c0 =>
        exact (Nat.not_succ_le_zero c0 (Nat.le_of_lt_succ h0)).elim
    | succ k =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))

theorem chromatic_tag_width_lower
    {k : Nat} (decode : Nat × Nat → Nat) (τ : Cand → Nat)
    (ha : decode (coarseReport .a, τ .a) = requiredAnswer .a)
    (hb : decode (coarseReport .b, τ .b) = requiredAnswer .b)
    (hka : τ .a < k) (hkb : τ .b < k) :
    max fiberChi0 fiberChi1 ≤ k := by
  have hne : τ .a ≠ τ .b := by
    intro hsame
    have hdec := shared_tag_same_pair decode τ hsame
    have hans : requiredAnswer .a = requiredAnswer .b :=
      ha.symm.trans (hdec.trans hb)
    exact (by decide : requiredAnswer .a ≠ requiredAnswer .b) hans
  have htwo : 2 ≤ k := two_values_below hka hkb hne
  have hmax : max fiberChi0 fiberChi1 = 2 := by decide
  rw [hmax]
  exact htwo

def afterLoop (c : Nat) : Nat := c
def afterEdge (c : Nat) : Nat := c - 1

theorem loop_leaves_count (c : Nat) : afterLoop c = c := rfl

theorem edge_drops_count (c : Nat) (h : 0 < c) : afterEdge c < c := by
  cases c with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ c => exact Nat.lt_succ_self c

inductive Added where
  | none
  | loopAtA
  | edgeAB
  deriving DecidableEq, Repr

def joined : Added → Bool
  | .none => false
  | .loopAtA => false
  | .edgeAB => true

def components (g : Added) : Nat :=
  if joined g then 1 else 2

theorem edge_versus_loop_components :
    components .loopAtA = components .none ∧
      components .edgeAB + 1 = components .none ∧
        components .edgeAB < components .none ∧
          afterLoop 2 = components .none ∧
            afterEdge 2 = components .edgeAB := by
  decide

structure Domination (X R : Type) where
  report : X → R
  rel : X → X → Prop
  irrefl : ∀ x, ¬ rel x x
  trans : ∀ x y z, rel x y → rel y z → rel x z
  inv : ∀ x y x' y', report x = report x' → report y = report y' → rel x y → rel x' y'

theorem sameReportBlocks
    {X R : Type} (D : Domination X R) {x y : X}
    (hxy : D.rel x y) (hs : D.report x = D.report y) : False := by
  have hxx : D.rel x x := D.inv x y x x rfl hs.symm hxy
  exact D.irrefl x hxx

theorem relAlong
    {X R : Type} {steps : Nat}
    (D : Domination X R)
    (chain : Fin (steps + 1) → X)
    (hstep : ∀ i : Fin steps,
      D.rel
        (chain ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        (chain ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩))
    (jVal : Nat)
    (i j : Fin (steps + 1))
    (hj : (j : Nat) = jVal)
    (hij : (i : Nat) < jVal) :
    D.rel (chain i) (chain j) := by
  induction jVal generalizing i j with
  | zero =>
    exact (Nat.not_lt_zero (i : Nat) hij).elim
  | succ k ih =>
    have hkSteps : k < steps := by
      have hlt : (j : Nat) < steps + 1 := j.isLt
      rw [hj] at hlt
      exact Nat.lt_of_succ_lt_succ hlt
    have hprevLt : k < steps + 1 := Nat.lt_succ_of_lt hkSteps
    let jprev : Fin (steps + 1) := ⟨k, hprevLt⟩
    have hmove : D.rel (chain jprev) (chain j) := by
      have hs := hstep ⟨k, hkSteps⟩
      have hL : (⟨k, Nat.lt_succ_of_lt hkSteps⟩ : Fin (steps + 1)) = jprev := by
        apply Fin.ext
        rfl
      have hR : (⟨k + 1, Nat.succ_lt_succ hkSteps⟩ : Fin (steps + 1)) = j := by
        apply Fin.ext
        exact hj.symm
      rw [hL, hR] at hs
      exact hs
    by_cases heq : (i : Nat) = k
    · have hi : i = jprev := by
        apply Fin.ext
        exact heq
      rw [hi]
      exact hmove
    · have hilt : (i : Nat) < k :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hij) heq
      have hrec : D.rel (chain i) (chain jprev) := ih i jprev rfl hilt
      exact D.trans (chain i) (chain jprev) (chain j) hrec hmove

theorem reportMapInjective
    {X : Type} {n steps : Nat}
    (D : Domination X (Fin n))
    (chain : Fin (steps + 1) → X)
    (hstep : ∀ i : Fin steps,
      D.rel
        (chain ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        (chain ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) :
    Function.Injective (fun i : Fin (steps + 1) => D.report (chain i)) := by
  intro a b hab
  rcases Nat.lt_trichotomy (a : Nat) (b : Nat) with hlt | heq | hgt
  · exact (sameReportBlocks D (relAlong D chain hstep (b : Nat) a b rfl hlt) hab).elim
  · exact Fin.ext heq
  · exact (sameReportBlocks D (relAlong D chain hstep (a : Nat) b a rfl hgt) hab.symm).elim

theorem slotPredLt {n j : Nat} (h : j < n + 2) : j - 1 < n + 1 := by
  cases j with
  | zero => exact Nat.zero_lt_succ n
  | succ j => exact Nat.lt_of_succ_lt_succ h

def shrink {n : Nat} (a j : Fin (n + 2)) : Fin (n + 1) :=
  if hlt : (j : Nat) < (a : Nat) then
    ⟨(j : Nat), by
      have ha : (a : Nat) ≤ n + 1 := Nat.le_of_lt_succ a.isLt
      exact Nat.lt_of_lt_of_le hlt ha⟩
  else
    ⟨(j : Nat) - 1, slotPredLt j.isLt⟩

theorem shrink_val_lt {n : Nat} {a j : Fin (n + 2)} (hbelow : (j : Nat) < (a : Nat)) :
    (shrink a j : Nat) = (j : Nat) := by
  unfold shrink
  split
  · rfl
  · rename_i hnot
    exact (hnot hbelow).elim

theorem shrink_val_ge {n : Nat} {a j : Fin (n + 2)} (hge : ¬ (j : Nat) < (a : Nat)) :
    (shrink a j : Nat) = (j : Nat) - 1 := by
  unfold shrink
  split
  · rename_i hlt
    exact (hge hlt).elim
  · rfl

theorem shrink_injective {n : Nat} (a : Fin (n + 2))
    {j1 j2 : Fin (n + 2)} (hne1 : j1 ≠ a) (hne2 : j2 ≠ a)
    (hs : shrink a j1 = shrink a j2) : j1 = j2 := by
  have hvals : (shrink a j1 : Nat) = (shrink a j2 : Nat) :=
    congrArg (fun z : Fin (n + 1) => (z : Nat)) hs
  by_cases p1 : (j1 : Nat) < (a : Nat)
  · by_cases p2 : (j2 : Nat) < (a : Nat)
    · apply Fin.ext
      rw [← shrink_val_lt p1, hvals, shrink_val_lt p2]
    · have hle : (a : Nat) ≤ (j2 : Nat) := (Nat.not_lt).mp p2
      have hneq : (a : Nat) ≠ (j2 : Nat) := by
        intro hv
        exact hne2 (Fin.ext hv.symm)
      have hgt : (a : Nat) < (j2 : Nat) := Nat.lt_of_le_of_ne hle hneq
      have hA : (a : Nat) ≤ (j2 : Nat) - 1 := Nat.le_sub_one_of_lt hgt
      have hj1 : (j1 : Nat) = (j2 : Nat) - 1 := by
        rw [← shrink_val_lt p1, hvals, shrink_val_ge p2]
      have hbad : (j1 : Nat) < (j1 : Nat) := by
        have hstep : (j1 : Nat) < (j2 : Nat) - 1 := Nat.lt_of_lt_of_le p1 hA
        rw [← hj1] at hstep
        exact hstep
      exact (Nat.lt_irrefl _ hbad).elim
  · by_cases p2 : (j2 : Nat) < (a : Nat)
    · have hle : (a : Nat) ≤ (j1 : Nat) := (Nat.not_lt).mp p1
      have hneq : (a : Nat) ≠ (j1 : Nat) := by
        intro hv
        exact hne1 (Fin.ext hv.symm)
      have hgt : (a : Nat) < (j1 : Nat) := Nat.lt_of_le_of_ne hle hneq
      have hA : (a : Nat) ≤ (j1 : Nat) - 1 := Nat.le_sub_one_of_lt hgt
      have hj2 : (j2 : Nat) = (j1 : Nat) - 1 := by
        rw [← shrink_val_lt p2, ← hvals, shrink_val_ge p1]
      have hbad : (j2 : Nat) < (j2 : Nat) := by
        have hstep : (j2 : Nat) < (j1 : Nat) - 1 := Nat.lt_of_lt_of_le p2 hA
        rw [← hj2] at hstep
        exact hstep
      exact (Nat.lt_irrefl _ hbad).elim
    · apply Fin.ext
      have hpos1 : 0 < (j1 : Nat) := by
        have hle : (a : Nat) ≤ (j1 : Nat) := (Nat.not_lt).mp p1
        have hneq : (a : Nat) ≠ (j1 : Nat) := by
          intro hv
          exact hne1 (Fin.ext hv.symm)
        exact Nat.zero_lt_of_lt (Nat.lt_of_le_of_ne hle hneq)
      have hpos2 : 0 < (j2 : Nat) := by
        have hle : (a : Nat) ≤ (j2 : Nat) := (Nat.not_lt).mp p2
        have hneq : (a : Nat) ≠ (j2 : Nat) := by
          intro hv
          exact hne2 (Fin.ext hv.symm)
        exact Nat.zero_lt_of_lt (Nat.lt_of_le_of_ne hle hneq)
      have hback1 : (j1 : Nat) - 1 + 1 = (j1 : Nat) :=
        Nat.sub_add_cancel (Nat.succ_le_of_lt hpos1)
      have hback2 : (j2 : Nat) - 1 + 1 = (j2 : Nat) :=
        Nat.sub_add_cancel (Nat.succ_le_of_lt hpos2)
      calc
        (j1 : Nat) = (j1 : Nat) - 1 + 1 := hback1.symm
        _ = (shrink a j1 : Nat) + 1 := by rw [← shrink_val_ge p1]
        _ = (shrink a j2 : Nat) + 1 := by rw [hvals]
        _ = (j2 : Nat) - 1 + 1 := by rw [shrink_val_ge p2]
        _ = (j2 : Nat) := hback2

def omitImage {m n : Nat} (f : Fin (m + 2) → Fin (n + 2)) (i : Fin (m + 1)) : Fin (n + 1) :=
  shrink (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) (f ⟨(i : Nat), Nat.lt_succ_of_lt i.isLt⟩)

theorem omitImage_injective {m n : Nat} (f : Fin (m + 2) → Fin (n + 2))
    (hf : Function.Injective f) : Function.Injective (omitImage f) := by
  intro i1 i2 hs
  unfold omitImage at hs
  have hne1 :
      f ⟨(i1 : Nat), Nat.lt_succ_of_lt i1.isLt⟩ ≠ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
    intro heq
    have hval := congrArg (fun z : Fin (m + 2) => (z : Nat)) (hf heq)
    exact (Nat.lt_irrefl _ (hval ▸ i1.isLt)).elim
  have hne2 :
      f ⟨(i2 : Nat), Nat.lt_succ_of_lt i2.isLt⟩ ≠ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
    intro heq
    have hval := congrArg (fun z : Fin (m + 2) => (z : Nat)) (hf heq)
    exact (Nat.lt_irrefl _ (hval ▸ i2.isLt)).elim
  have hjs := shrink_injective _ hne1 hne2 hs
  have hi := hf hjs
  apply Fin.ext
  exact congrArg (fun z : Fin (m + 2) => (z : Nat)) hi

theorem two_into_one {m : Nat} (f : Fin (m + 2) → Fin 1) (hf : Function.Injective f) : False := by
  let i0 : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
  let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
  have hne : i0 ≠ i1 := by
    intro h
    exact Nat.succ_ne_self 0 (congrArg (fun z : Fin (m + 2) => (z : Nat)) h).symm
  have heq : f i0 = f i1 := by
    apply Fin.ext
    have h0 : (f i0 : Nat) = 0 := (Nat.lt_one_iff).mp (f i0).isLt
    have h1 : (f i1 : Nat) = 0 := (Nat.lt_one_iff).mp (f i1).isLt
    rw [h0, h1]
  exact hne (hf heq)

theorem finInjectiveLe {a b : Nat} (f : Fin a → Fin b) (hf : Function.Injective f) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
    cases b with
    | zero => exact (f ⟨0, Nat.zero_lt_succ a⟩).elim0
    | succ b =>
      cases a with
      | zero => exact Nat.succ_le_succ (Nat.zero_le b)
      | succ aPred =>
        cases b with
        | zero => exact (two_into_one (m := aPred) f hf).elim
        | succ bPred =>
          have hle : Nat.succ aPred ≤ Nat.succ bPred :=
            ih (omitImage (m := aPred) (n := bPred) f)
              (omitImage_injective (m := aPred) (n := bPred) f hf)
          exact Nat.succ_le_succ hle

theorem le_sub_one_of_succ_le {steps n : Nat} (h : steps + 1 ≤ n) : steps ≤ n - 1 := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero steps h).elim
  | succ n => exact Nat.le_of_succ_le_succ h

-- SW-12
theorem strict_improvement_horizon
    {X : Type} {n steps : Nat}
    (D : Domination X (Fin n))
    (chain : Fin (steps + 1) → X)
    (hstep : ∀ i : Fin steps,
      D.rel
        (chain ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
        (chain ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)) :
    steps ≤ n - 1 := by
  have hinj := reportMapInjective D chain hstep
  exact le_sub_one_of_succ_le (finInjectiveLe (fun i => D.report (chain i)) hinj)

def localProduct (e1 e2 : Int) : Int := e1 * e2

def globalMinusLocal (eg e1 e2 : Int) : Int :=
  eg - localProduct e1 e2

theorem lggr_defect_neg_one :
    localProduct 1 1 = 1 ∧ globalMinusLocal 0 1 1 = -1 := by
  decide

#print axioms quotient_factorization_iff
#print axioms coordinate_sum_collision
#print axioms no_coordinate_sum_decoder
#print axioms three_bit_join_empty
#print axioms three_bit_positive_control
#print axioms chromatic_tag_width_lower
#print axioms edge_versus_loop_components
#print axioms strict_improvement_horizon
#print axioms lggr_defect_neg_one

end WolandSwarmCore
