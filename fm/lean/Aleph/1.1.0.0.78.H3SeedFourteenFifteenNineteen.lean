/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedFourteenFifteenNineteen.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fourteenth, fifteenth, and nineteenth seeds

Pin: `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Core Lean 4.33.0 only. Each proof is closed.

Sources named by the theorems below:

* `paper/fourteenth/claim_ledger.md` (D3, D5–D8, D12), `lean4/Fourteenth/Step.lean`,
  `lean4/Fourteenth/Compare.lean`, `code/fourteenth/leftover.py`,
  `code/fourteenth/state.py` (`canonical_tagged`), `code/eighth/changes.py`,
  `code/ninth/explore.py`
* `paper/fifteenth/claim_ledger.md` (D3–D8, D12), `lean4/Fifteenth/Step.lean`,
  `lean4/Fifteenth/Compare.lean`, `code/fifteenth/admission.py`,
  `code/fifteenth/explore.py`
* `paper/nineteenth/claim_ledger.md` (N4–N8, N11–N13), `lean4/Nineteenth/Partial.lean`,
  `lean4/H3V7N5QF/Finite.lean` (`addTerm`, `identify`), `code/nineteenth/changes.py`

`AdmissionCount` is the sixteenth aggregate and is not used.

One layer is named on each theorem. Unproved derived rows of the fourteenth and
fifteenth ledgers are D9, D10, and D11 (the ninth's fewest-changes, non-product,
and has-a-term criterion on every state). Nineteenth O1, a closed form for 68
and 19, stays open. Those gaps are not theorems here.
-/

namespace H3SeedFourteenFifteenNineteen

/-! ## Fourteenth: leftover is a writing, not an assertion -/

inductive Rel14
  | r
  | s
  deriving DecidableEq, Repr, BEq

inductive LeftWriting
  | nothing
  | pair (x y : Nat)
  | merge (u : Nat)
  deriving DecidableEq, Repr, BEq

/-- An assertion word is `xry` or `xsy`. Leftover is neither. -/
inductive AssertionWord
  | xry
  | xsy
  deriving DecidableEq

def asAssertion : LeftWriting → Option AssertionWord := fun _ => none

/-- Layer: formal distinction. D3. A leftover writing is nothing, a pair with no
relation, or a merge tag. -/
theorem leftover_split (L : LeftWriting) :
    L = .nothing ∨ (∃ x y, L = .pair x y) ∨ (∃ u, L = .merge u) := by
  cases L with
  | nothing => exact Or.inl rfl
  | pair x y => exact Or.inr (Or.inl ⟨x, y, rfl⟩)
  | merge u => exact Or.inr (Or.inr ⟨u, rfl⟩)

/-- Layer: formal distinction. D3. No leftover writing is an assertion of `r` or of `s`. -/
theorem leftover_not_assertion (L : LeftWriting) : asAssertion L = none := rfl

/-- The sixth seed's answer is a different kind of record. Leftover has none. -/
def isAnswer : LeftWriting → Bool := fun _ => false

/-- Layer: formal distinction. D4, the chosen fact that a leftover carries no answer. -/
theorem leftover_not_answer (L : LeftWriting) : isAnswer L = false := rfl

def leftoverOfRemove (_q : Rel14) (x y : Nat) : LeftWriting := .pair x y

/-- Layer: formal distinction. D5. The pair writing of a removal does not read the relation. -/
theorem r_leftover_is_s (q q' : Rel14) (x y : Nat) :
    leftoverOfRemove q x y = leftoverOfRemove q' x y := rfl

/-- Layer: formal distinction. D6. Leftover of a removal is not leftover of an addition. -/
theorem leftover_remove_ne_nothing (q : Rel14) (x y : Nat) :
    leftoverOfRemove q x y ≠ .nothing := by
  intro h
  cases h

def clearingIsKind : LeftWriting → Bool := fun _ => false

/-- Layer: formal distinction. D6. Clearing a leftover is not one of the four kinds. -/
theorem clearing_not_a_kind (L : LeftWriting) : clearingIsKind L = false := rfl

/-- Layer: formal distinction. D7. There is no third relation beside `r` and `s`. -/
theorem rel_two (q : Rel14) : q = .r ∨ q = .s := by
  cases q <;> simp

def leftoverIdentify (u : Nat) : LeftWriting := .merge u

/-- Layer: formal distinction. D8. An identification leaves a merge writing, not an assertion. -/
theorem leftover_identify_merge (u : Nat) : leftoverIdentify u = .merge u := rfl

structure Atom14 where
  q : Rel14
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BEq

structure St14 where
  n : Nat
  A : List Atom14
  deriving DecidableEq, Repr

namespace St14

def size (G : St14) : Nat := G.n + G.A.length

def addTerm (G : St14) : St14 := ⟨G.n + 1, G.A⟩

def add (G : St14) (a : Atom14) : St14 := ⟨G.n, a :: G.A⟩

def delA (a : Atom14) : List Atom14 → List Atom14
  | [] => []
  | b :: bs => if a == b then bs else b :: delA a bs

def remove (G : St14) (a : Atom14) : St14 := ⟨G.n, delA a G.A⟩

/-- `x < y`. Term `y` is written `x`; later terms shift down. Assertions add. -/
def idMap (x y t : Nat) : Nat :=
  if t == y then x else if t > y then t - 1 else t

def mapA (x y : Nat) : List Atom14 → List Atom14
  | [] => []
  | a :: as => ⟨a.q, idMap x y a.x, idMap x y a.y⟩ :: mapA x y as

def identify (G : St14) (x y : Nat) : St14 := ⟨G.n - 1, mapA x y G.A⟩

end St14

def empty14 : St14 := ⟨0, []⟩

def oneTerm14 : St14 := ⟨1, []⟩

def ara : Atom14 := ⟨.r, 0, 0⟩

structure Tagged14 where
  state : St14
  left : LeftWriting
  deriving DecidableEq, Repr

def tagStart : Tagged14 := ⟨empty14, .nothing⟩

inductive TagStep : Tagged14 → Tagged14 → Prop
  | addTerm (G : St14) (L : LeftWriting) :
      TagStep ⟨G, L⟩ ⟨G.addTerm, .nothing⟩
  | add (G : St14) (L : LeftWriting) (a : Atom14) (hx : a.x < G.n) (hy : a.y < G.n) :
      TagStep ⟨G, L⟩ ⟨G.add a, .nothing⟩
  | remove (G : St14) (L : LeftWriting) (a : Atom14) (h : a ∈ G.A) :
      TagStep ⟨G, L⟩ ⟨G.remove a, .pair a.x a.y⟩
  | identify (G : St14) (L : LeftWriting) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y) :
      TagStep ⟨G, L⟩ ⟨G.identify x y, .merge x⟩

/-- Reachability from the empty tagged start. The start is a constructor, not an index. -/
inductive Reach14 : Tagged14 → Nat → Prop
  | refl : Reach14 tagStart 0
  | step {t u : Tagged14} {n : Nat} : Reach14 t n → TagStep t u → Reach14 u (n + 1)

def withLoop : St14 := ⟨1, [ara]⟩

def twoBare : St14 := ⟨2, []⟩

theorem reachNothing : Reach14 ⟨oneTerm14, .nothing⟩ 1 :=
  Reach14.step Reach14.refl (TagStep.addTerm empty14 .nothing)

theorem reachLoop : Reach14 ⟨withLoop, .nothing⟩ 2 :=
  Reach14.step reachNothing
    (TagStep.add oneTerm14 .nothing ara (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0))

theorem reachPair : Reach14 ⟨oneTerm14, .pair 0 0⟩ 3 :=
  Reach14.step reachLoop (TagStep.remove withLoop .nothing ara (List.Mem.head []))

theorem reachTwo : Reach14 ⟨twoBare, .nothing⟩ 2 :=
  Reach14.step reachNothing (TagStep.addTerm oneTerm14 .nothing)

theorem reachMerge : Reach14 ⟨oneTerm14, .merge 0⟩ 3 :=
  Reach14.step reachTwo
    (TagStep.identify twoBare .nothing 0 1 (Nat.zero_lt_succ 1) (Nat.lt_succ_self 1) (Nat.zero_lt_succ 0))

/-- Layer: formal distinction. D12, the three one-term results under C-F2. -/
theorem three_one_term_results :
    Reach14 ⟨oneTerm14, .nothing⟩ 1 ∧
    Reach14 ⟨oneTerm14, .pair 0 0⟩ 3 ∧
    Reach14 ⟨oneTerm14, .merge 0⟩ 3 ∧
    (⟨oneTerm14, .nothing⟩ : Tagged14) ≠ ⟨oneTerm14, .pair 0 0⟩ ∧
    (⟨oneTerm14, .nothing⟩ : Tagged14) ≠ ⟨oneTerm14, .merge 0⟩ ∧
    (⟨oneTerm14, .pair 0 0⟩ : Tagged14) ≠ ⟨oneTerm14, .merge 0⟩ := by
  refine ⟨reachNothing, reachPair, reachMerge, ?_, ?_, ?_⟩
  · intro h
    injection h with _ hL
    cases hL
  · intro h
    injection h with _ hL
    cases hL
  · intro h
    injection h with _ hL
    cases hL

/-- Layer: operational specification. A state with an assertion is not reached in fewer than two steps. -/
theorem atoms_need_two {t : Tagged14} {k : Nat} (h : Reach14 t k) (ha : t.state.A ≠ []) : 2 ≤ k := by
  cases h with
  | refl =>
    exact absurd (rfl : tagStart.state.A = []) ha
  | step hpred st =>
    cases hpred with
    | refl =>
      cases st with
      | addTerm => exact absurd (rfl : (empty14.addTerm).A = []) ha
      | add _ _ _ hx _ => cases hx
      | remove _ _ _ hm => cases hm
      | identify _ _ _ _ hx _ _ => cases hx
    | step _ _ =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

/-- Task: reach the one-term state tagged by the pair a removal leaves (`0ℓ0`), from the empty start.
    Comparison class: sequences of tagged steps (add a term, add an assertion,
    remove an assertion, identify two terms).
    Cost measure: the number of tagged steps. The remove-minimum on this class is three changes.
    The one-term size is 1, which is not that cost. -/
theorem pair_tag_lower {t : Tagged14} {k x y : Nat}
    (h : Reach14 t k) (hp : t.left = .pair x y) : 3 ≤ k := by
  match h with
  | .refl =>
    cases hp
  | .step hpred st =>
    cases st with
    | addTerm _ _ => cases hp
    | add _ _ _ _ _ => cases hp
    | identify _ _ _ _ _ _ _ => cases hp
    | remove G L a hm =>
      have ha : (⟨G, L⟩ : Tagged14).state.A ≠ [] := by
        intro hnil
        rw [hnil] at hm
        cases hm
      exact Nat.succ_le_succ (atoms_need_two hpred ha)

/-- Layer: operational specification. D12. The pair tag on the one-term state costs 3,
    and 3 is the least such cost. -/
theorem pair_tag_minimum :
    Reach14 ⟨oneTerm14, .pair 0 0⟩ 3 ∧
      ∀ k, Reach14 ⟨oneTerm14, .pair 0 0⟩ k → 3 ≤ k :=
  ⟨reachPair, fun _ h => pair_tag_lower h rfl⟩

/-- Layer: operational specification. D12. Size of the one-term state is 1, and the
pair tag is reached in a number of steps other than that size. The route is an upper bound. -/
theorem tagged_cost_fails14 :
    oneTerm14.size = 1 ∧ ∃ k, k ≠ oneTerm14.size ∧ Reach14 ⟨oneTerm14, .pair 0 0⟩ k := by
  refine ⟨rfl, 3, ?_, reachPair⟩
  decide

/-! ## Fifteenth: reaching is not the admitted record -/

inductive Admission
  | notAdmitted
  | admitted
  deriving DecidableEq, Repr

def reaching : Admission := .notAdmitted

def admittedMark : Admission := .admitted

/-- Layer: formal distinction. D3. Admission is one of the two records. -/
theorem admission_split (A : Admission) : A = .notAdmitted ∨ A = .admitted := by
  cases A <;> simp

def admissionAsAssertion : Admission → Option AssertionWord := fun _ => none

/-- Layer: formal distinction. D3. Neither record is an assertion of `r` or of `s`. -/
theorem admission_not_assertion (A : Admission) : admissionAsAssertion A = none := rfl

/-- Layer: formal distinction. D4. The record that reaching leaves is not-admitted. -/
theorem reaching_does_not_admit : reaching = .notAdmitted := rfl

/-- Layer: formal distinction. D4. Reaching and admitting are different records. -/
theorem reaching_ne_admitted : reaching ≠ admittedMark := by
  intro h
  cases h

def namesRelation : Admission → Option Rel14 := fun _ => none

/-- Layer: formal distinction. D5 and D8. The admission record names no relation,
so it does not constrain `r` or `s`. -/
theorem admission_names_no_relation (A : Admission) : namesRelation A = none := rfl

structure AdmTag where
  state : St14
  adm : Admission
  deriving DecidableEq, Repr

def admStart : AdmTag := ⟨empty14, .notAdmitted⟩

inductive AdmStep : AdmTag → AdmTag → Prop
  | addTerm (G : St14) (a : Admission) :
      AdmStep ⟨G, a⟩ ⟨G.addTerm, .notAdmitted⟩
  | add (G : St14) (a : Admission) (atom : Atom14) (hx : atom.x < G.n) (hy : atom.y < G.n) :
      AdmStep ⟨G, a⟩ ⟨G.add atom, .notAdmitted⟩
  | remove (G : St14) (a : Admission) (atom : Atom14) (h : atom ∈ G.A) :
      AdmStep ⟨G, a⟩ ⟨G.remove atom, .notAdmitted⟩
  | identify (G : St14) (a : Admission) (x y : Nat) (hx : x < G.n) (hy : y < G.n) (hxy : x < y) :
      AdmStep ⟨G, a⟩ ⟨G.identify x y, .notAdmitted⟩
  | record (G : St14) :
      AdmStep ⟨G, .notAdmitted⟩ ⟨G, .admitted⟩

inductive AdmReach : AdmTag → Nat → Prop
  | refl : AdmReach admStart 0
  | step {t u : AdmTag} {n : Nat} : AdmReach t n → AdmStep t u → AdmReach u (n + 1)

/-- Layer: formal distinction. D6. A four-kind change leaves not-admitted.
Recording admission keeps the state and is not one of those four kinds. -/
theorem step_reaches_not_or_record {t u : AdmTag} (h : AdmStep t u) :
    u.adm = .notAdmitted ∨
      (t.adm = .notAdmitted ∧ u.adm = .admitted ∧ t.state = u.state) := by
  cases h with
  | addTerm => exact Or.inl rfl
  | add => exact Or.inl rfl
  | remove => exact Or.inl rfl
  | identify => exact Or.inl rfl
  | record => exact Or.inr ⟨rfl, rfl, rfl⟩

/-- Layer: operational specification. D6. Every reached state can be admitted by a step
that is not a change of the four kinds. -/
theorem every_reached_can_be_admitted (G : St14) :
    AdmStep ⟨G, .notAdmitted⟩ ⟨G, .admitted⟩ :=
  AdmStep.record G

theorem admOneNot : AdmReach ⟨oneTerm14, .notAdmitted⟩ 1 :=
  AdmReach.step AdmReach.refl (AdmStep.addTerm empty14 .notAdmitted)

theorem admOneYes : AdmReach ⟨oneTerm14, .admitted⟩ 2 :=
  AdmReach.step admOneNot (AdmStep.record oneTerm14)

theorem one_not_lower {t : AdmTag} {k : Nat}
    (h : AdmReach t k) (hp : t = ⟨oneTerm14, .notAdmitted⟩) : 1 ≤ k := by
  match h with
  | .refl => cases hp
  | .step _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Task: reach the one-term state with the admitted tag from the empty not-admitted start.
    Comparison class: tagged steps of the four kinds, plus the admission record.
    Cost measure: the number of tagged steps. The admitted-tag minimum is two acts. -/
theorem admitted_tag_lower {t : AdmTag} {k : Nat}
    (h : AdmReach t k) (hp : t = ⟨oneTerm14, .admitted⟩) : 2 ≤ k := by
  match h with
  | .refl => cases hp
  | .step hpred st =>
    cases st with
    | addTerm _ _ =>
      injection hp with _ ha
      cases ha
    | add _ _ _ _ _ =>
      injection hp with _ ha
      cases ha
    | remove _ _ _ _ =>
      injection hp with _ ha
      cases ha
    | identify _ _ _ _ _ _ _ =>
      injection hp with _ ha
      cases ha
    | record _ =>
      cases hp
      exact Nat.succ_le_succ (one_not_lower hpred rfl)

/-- Layer: formal distinction. D12. The one-term state is two results. -/
theorem two_one_term_results :
    AdmReach ⟨oneTerm14, .notAdmitted⟩ 1 ∧
    AdmReach ⟨oneTerm14, .admitted⟩ 2 ∧
    (⟨oneTerm14, .notAdmitted⟩ : AdmTag) ≠ ⟨oneTerm14, .admitted⟩ := by
  refine ⟨admOneNot, admOneYes, ?_⟩
  intro h
  injection h with _ ha
  cases ha

/-- Layer: operational specification. D12. The admitted tag costs 2, and 2 is the least such cost. -/
theorem admitted_tag_minimum :
    AdmReach ⟨oneTerm14, .admitted⟩ 2 ∧
      ∀ k, AdmReach ⟨oneTerm14, .admitted⟩ k → 2 ≤ k :=
  ⟨admOneYes, fun _ h => admitted_tag_lower h rfl⟩

/-- Layer: operational specification. D12. Size is 1; the admitted copy is reached in another number of steps. -/
theorem tagged_cost_fails15 :
    oneTerm14.size = 1 ∧ ∃ k, k ≠ oneTerm14.size ∧ AdmReach ⟨oneTerm14, .admitted⟩ k := by
  refine ⟨rfl, 2, ?_, admOneYes⟩
  decide

/-! ## Nineteenth: one pair is rewritten, and the term count does not fall -/

def eraseNat (t : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = t then xs else x :: eraseNat t xs

def insertNat (t : Nat) : List Nat → List Nat
  | [] => [t]
  | x :: xs => if t = x then x :: xs else x :: insertNat t xs

def eraseP (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | q :: qs => if p.1 = q.1 ∧ p.2 = q.2 then qs else q :: eraseP p qs

def insertP (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: qs => if p.1 = q.1 ∧ p.2 = q.2 then q :: qs else q :: insertP p qs

def subTerm (u v survivor t : Nat) : Nat :=
  if t = u ∨ t = v then survivor else t

def rewritePair (p : Nat × Nat) (u v survivor : Nat) : Nat × Nat :=
  (subTerm u v survivor p.1, subTerm u v survivor p.2)

structure St where
  terms : List Nat
  pairs : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

namespace St

def card (s : St) : Nat := s.terms.length

def addTerm (s : St) (t : Nat) : St := { s with terms := insertNat t s.terms }

def addAssertion (s : St) (x y : Nat) : St := { s with pairs := insertP (x, y) s.pairs }

def remove (s : St) (p : Nat × Nat) : St := { s with pairs := eraseP p s.pairs }

def mergeTerm (u v t : Nat) : Nat := if t = v then u else t

def mapPairs (u v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => (mergeTerm u v p.1, mergeTerm u v p.2) :: mapPairs u v ps

/-- Base identification: both terms are replaced by `u` in every assertion, and `v` is dropped. -/
def identify (s : St) (u v : Nat) : St :=
  { terms := eraseNat v s.terms
    pairs := mapPairs u v s.pairs
    a := mergeTerm u v s.a
    b := mergeTerm u v s.b }

end St

def performPartial (s : St) (p : Nat × Nat) (u v survivor : Nat) : St :=
  { s with pairs := insertP (rewritePair p u v survivor) (eraseP p s.pairs) }

/-- Layer: operational specification. N4. Rewriting one pair leaves the terms. -/
theorem performPartial_terms (s : St) (p : Nat × Nat) (u v survivor : Nat) :
    (performPartial s p u v survivor).terms = s.terms := rfl

theorem subTerm_left (u v survivor : Nat) : subTerm u v survivor u = survivor := by
  unfold subTerm
  rw [if_pos (Or.inl rfl)]

theorem subTerm_right (u v survivor : Nat) : subTerm u v survivor v = survivor := by
  unfold subTerm
  rw [if_pos (Or.inr rfl)]

/-- Layer: structural obstruction. N5. A pair that already names both terms becomes a loop. -/
theorem cooccur_is_loop (u v survivor : Nat) :
    rewritePair (u, v) u v survivor = (survivor, survivor) := by
  simp [rewritePair, subTerm_left, subTerm_right]

def givenA : St := ⟨[0, 1], [(0, 1)], 0, 1⟩

def oneTerm : St := ⟨[0], [], 0, 0⟩

def side : St := ⟨[0, 1, 2], [(0, 2)], 0, 1⟩

def sideOut : St := ⟨[0, 1, 2], [(1, 2)], 0, 1⟩

/-- Layer: operational specification. N6. Writing `1` for `0` in `0 r 2` yields `1 r 2`. -/
theorem side_partial_eq : performPartial side (0, 2) 0 1 1 = sideOut := rfl

def Legal (s : St) : Prop := ∀ x y, (x, y) ∈ s.pairs → x ≠ y

/-- Layer: operational specification. N6. The one-sided outcome asserts no loop. -/
theorem side_partial_legal : Legal sideOut := by
  intro x y hxy
  cases hxy with
  | head => decide
  | tail _ h => cases h

/-- Layer: operational specification. N6. The one-sided rewrite is not the base identification. -/
theorem side_not_identify : performPartial side (0, 2) 0 1 1 ≠ side.identify 0 1 := by
  intro h
  have hc := congrArg St.card h
  have hL : (performPartial side (0, 2) 0 1 1).card = 3 := rfl
  have hR : (side.identify 0 1).card = 2 := rfl
  rw [hL, hR] at hc
  exact absurd hc (by decide : (3 ≠ 2))

/-- Layer: operational specification. N7. The base identification of what is given has fewer terms. -/
theorem identify_smaller : (givenA.identify 0 1).card < givenA.card := by
  have hL : (givenA.identify 0 1).card = 1 := rfl
  have hR : givenA.card = 2 := rfl
  rw [hL, hR]
  exact Nat.lt_succ_self 1

inductive PStep : St → St → Prop
  | rewriteOne (s : St) (p : Nat × Nat) (u v survivor : Nat) :
      PStep s (performPartial s p u v survivor)
  | addTerm (s : St) (t : Nat) : PStep s (s.addTerm t)
  | addAssertion (s : St) (x y : Nat) : PStep s (s.addAssertion x y)
  | remove (s : St) (p : Nat × Nat) : PStep s (s.remove p)

inductive PReach : St → St → Prop
  | refl (s : St) : PReach s s
  | step {s t u : St} : PReach s t → PStep t u → PReach s u

theorem length_insert_ge (t : Nat) (l : List Nat) : l.length ≤ (insertNat t l).length := by
  induction l with
  | nil =>
    unfold insertNat
    exact Nat.zero_le _
  | cons _ _ ih =>
    unfold insertNat
    split
    · exact Nat.le_refl _
    · exact Nat.succ_le_succ ih

/-- Layer: structural obstruction. N8 and N13. No change in the superset lowers the term count.
`PStep` allows any pair rewrite, any added assertion, and a repeated term. -/
theorem PStep.card_ge {s t : St} (h : PStep s t) : s.card ≤ t.card := by
  cases h with
  | rewriteOne => exact Nat.le_refl _
  | addTerm t => exact length_insert_ge t s.terms
  | addAssertion => exact Nat.le_refl _
  | remove => exact Nat.le_refl _

/-- Layer: structural obstruction. N8 and N13. Along every sequence the term count does not fall. -/
theorem PReach.card_ge {s t : St} (h : PReach s t) : s.card ≤ t.card := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ st ih => exact Nat.le_trans ih (PStep.card_ge st)

/-- Layer: operational specification. N8. -/
theorem givenA_card : givenA.card = 2 := rfl

/-- Layer: operational specification. N8. -/
theorem oneTerm_card : oneTerm.card = 1 := rfl

/-- Task: reach the one-term state from what is given (`arb`, terms `a` and `b`).
    Comparison class: sequences of `PStep` (one-pair rewrite, add a term, add an assertion, remove).
    Cost measure: the number of terms. The term count does not fall, so the one-term state is below every reachable count. -/
theorem oneTerm_unreachable : ¬ PReach givenA oneTerm := by
  intro h
  have hle := PReach.card_ge h
  rw [givenA_card, oneTerm_card] at hle
  exact Nat.not_succ_le_self 1 hle

/-- Layer: structural obstruction. N11 is refuted. Iterating one-pair rewrites does not recover
the base's one-term result. -/
theorem global_identification_not_recovered : ¬ PReach givenA oneTerm :=
  oneTerm_unreachable

/-- Layer: operational specification. N12. Adding a term adds no assertion, so a legal state stays legal. -/
theorem addTerm_preserves_legal (s : St) (t : Nat) (hs : Legal s) : Legal (s.addTerm t) := by
  intro x y hp
  unfold St.addTerm at hp
  exact hs x y hp

/-- Layer: operational specification. N12. Every state has a next step, so there is no last result. -/
theorem no_last_result (s : St) : ∃ u, PStep s u :=
  ⟨s.addTerm 0, PStep.addTerm s 0⟩

def maxTerm : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxTerm xs)

def fresh (s : St) : Nat := maxTerm s.terms + 1

theorem maxTerm_mem_le (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ maxTerm l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left x (maxTerm ys)
    · exact Nat.le_trans (ih h) (Nat.le_max_right y (maxTerm ys))

theorem fresh_not_mem (s : St) : fresh s ∉ s.terms := by
  intro h
  have hle := maxTerm_mem_le s.terms (fresh s) h
  unfold fresh at hle
  exact Nat.not_succ_le_self (maxTerm s.terms) hle

theorem length_insert_new {t : Nat} {l : List Nat} (h : t ∉ l) :
    (insertNat t l).length = l.length + 1 := by
  induction l with
  | nil =>
    unfold insertNat
    rfl
  | cons x xs ih =>
    have hne : t ≠ x := by
      intro heq
      subst heq
      exact h (List.Mem.head xs)
    have htail : t ∉ xs := by
      intro ht
      exact h (List.mem_cons.mpr (Or.inr ht))
    unfold insertNat
    rw [if_neg hne]
    simp [ih htail]

/-- Layer: operational specification. N12. A fresh term raises the count, so the results do not stop. -/
theorem card_can_rise (s : St) : s.card < (s.addTerm (fresh s)).card := by
  have hlen := length_insert_new (fresh_not_mem s)
  simp [St.card, St.addTerm, hlen]

/-- Task: return inside 3 terms after a state with at least 4 terms.
    Comparison class: sequences of `PStep`.
    Cost measure: term-set cardinality. It does not fall, so the return is impossible. -/
theorem four_does_not_return {u t : St} (h : PReach u t) (hu : 4 ≤ u.card) (ht : t.card ≤ 3) :
    False := by
  have hle := PReach.card_ge h
  have : 4 ≤ 3 := Nat.le_trans hu (Nat.le_trans hle ht)
  exact Nat.not_succ_le_self 3 this

inductive BReach : St → St → Prop
  | refl (s : St) : BReach s s
  | step {s t u : St} : BReach s t → PStep t u → u.card ≤ 3 → BReach s u

/-- Layer: structural obstruction. N13. A result with at most 3 terms is reached by a chain
that never has 4 or more terms. The bounded closure is every such result. -/
theorem reachable_inside_three {s t : St} (h : PReach s t) (ht : t.card ≤ 3) : BReach s t := by
  induction h with
  | refl =>
    exact BReach.refl s
  | step _ st ih =>
    exact BReach.step (ih (Nat.le_trans (PStep.card_ge st) ht)) st ht

end H3SeedFourteenFifteenNineteen
