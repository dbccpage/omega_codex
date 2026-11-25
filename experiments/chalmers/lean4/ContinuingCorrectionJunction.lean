import Init

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Chalmers.ContinuingCorrectionJunction

/-!
Standalone Lean 4.33.0 formalization for Wave-1 Slice M1b:
Continuing Correction, 4-to-2 Equivariant Split, and Two-Look Rim Junction
(`UM-02`, `SD-07`, `CH-01`, aligned with `WitnessedDifference.EdgeWithoutNodes`
`DER-9167`, `OmegaCodex.IncidenceIdentity` `DER-9140`, `Breaking` `OWE-3566`,
and `ControllerCategory` `DER-16412`).

 Provenance: consolidated from off-context verified swarm packets in
`evidence/m1b_twolook_junction_swarm_receipt.json`:
- `01_proposer_fugu_ultra` (`fugu:fugu-ultra`, `resp-dcf43a4278c0`)
- `02_opponent_openai_frontier` (`openai:gpt-6.2-sol`, `resp_0653c1f71726b015016b037f8c3e1087d283f938893c3abbaf`)
- `03_hygiene_gpt54_mini` (`openai:gpt-5.4-mini`, `resp_0b739c91049f0ab7016b037f8c3e5887d2b90539df282f845b`)
-/

-- ============================================================================
-- Section 1: EdgeWithoutNodes Incidence Primitives & End-Exchange Equivariance
-- ============================================================================

abbrev Pole (I : Type) := I × Bool

def poleExchange {I : Type} (p : Pole I) : Pole I :=
  (p.1, !p.2)

def LocallyDistinct {I X : Type} (fill : Pole I → X) : Prop :=
  ∀ i : I, fill (i, false) ≠ fill (i, true)

def Touch {X : Type} (fill : Pole Bool → X) : Prop :=
  ∃ a b : Bool, fill (false, a) = fill (true, b)

def EndExchangeEquivariant {R : Type} (exch : R → R) (split : Pole Bool → R) : Prop :=
  ∀ p : Pole Bool, split (p.1, !p.2) = exch (split p)

def DisjointEquivariantSplit {R : Type} (exch : R → R) (split : Pole Bool → R) : Prop :=
  LocallyDistinct split ∧ EndExchangeEquivariant exch split ∧ ¬ Touch split

inductive LocalQuestion (I : Type) where
  | same (edge : I) (a b : Bool)
  deriving DecidableEq, Repr

def answer {I : Type} : LocalQuestion I → Prop
  | .same _ a b => a = b

def reading {I X : Type} (fill : Pole I → X) : LocalQuestion I → Prop
  | .same i a b => fill (i, a) = fill (i, b)

theorem local_identity_iff {I X : Type} {fill : Pole I → X}
    (apart : LocallyDistinct fill) (i : I) (a b : Bool) :
    fill (i, a) = fill (i, b) ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b
    · rfl
    · exact (apart i h).elim
    · exact (apart i h.symm).elim
    · rfl
  · intro h
    cases h
    rfl

theorem reading_iff_answer {I X : Type} {fill : Pole I → X}
    (apart : LocallyDistinct fill) (q : LocalQuestion I) :
    reading fill q ↔ answer q := by
  cases q with
  | same i a b => exact local_identity_iff apart i a b

def pathFill : Pole Bool → Fin 3
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 1
  | (true, true) => 2

def freshFill (p : Pole Bool) : Pole Bool := p

theorem path_has_one_junction :
    LocallyDistinct pathFill ∧
    ∀ a b : Bool, pathFill (false, a) = pathFill (true, b) ↔ a = true ∧ b = false := by
  constructor
  · intro i
    cases i <;> decide
  · intro a b
    cases a <;> cases b <;> decide

theorem disjoint_has_no_junction :
    LocallyDistinct freshFill ∧ ¬ Touch freshFill := by
  constructor
  · intro i h
    exact Bool.noConfusion (congrArg Prod.snd h)
  · intro ⟨a, b, h⟩
    exact Bool.noConfusion (congrArg Prod.fst h)

-- ============================================================================
-- Section 2: Fin 3 Involution Obstruction (0/8 FPF, 0/27 Total) & 4->2 Split
-- ============================================================================

private theorem fin3_exhaust (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x
  decide

private theorem fin3_ne01 : (0 : Fin 3) ≠ 1 := by decide
private theorem fin3_ne02 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin3_ne12 : (1 : Fin 3) ≠ 2 := by decide

theorem fin3_no_fixed_point_free_involution :
    ¬ ∃ e : Fin 3 → Fin 3, (∀ x : Fin 3, e (e x) = x) ∧ (∀ x : Fin 3, e x ≠ x) := by
  intro ⟨e, hinv, hfix⟩
  rcases fin3_exhaust (e 0) with h00 | h01 | h02
  · exact hfix 0 h00
  · have h10 : e 1 = 0 := (congrArg e h01).symm.trans (hinv 0)
    rcases fin3_exhaust (e 2) with h20 | h21 | h22
    · exact fin3_ne12 (h01.symm.trans ((congrArg e h20).symm.trans (hinv 2)))
    · exact fin3_ne02 (h10.symm.trans ((congrArg e h21).symm.trans (hinv 2)))
    · exact hfix 2 h22
  · have h20 : e 2 = 0 := (congrArg e h02).symm.trans (hinv 0)
    rcases fin3_exhaust (e 1) with h10 | h11 | h12
    · exact fin3_ne12 ((h02.symm.trans ((congrArg e h10).symm.trans (hinv 1))).symm)
    · exact hfix 1 h11
    · exact fin3_ne01 (h20.symm.trans ((congrArg e h12).symm.trans (hinv 1)))

theorem fin3_no_surjective_equivariant_split :
    ¬ ∃ (exch : Fin 3 → Fin 3) (split : Pole Bool → Fin 3),
        LocallyDistinct split ∧
        EndExchangeEquivariant exch split ∧
        (∀ r : Fin 3, ∃ p : Pole Bool, split p = r) := by
  intro ⟨exch, split, hloc, heq, hsurj⟩
  apply fin3_no_fixed_point_free_involution
  refine ⟨exch, ?_, ?_⟩
  · intro r
    obtain ⟨⟨i, b⟩, rfl⟩ := hsurj r
    have h1 : exch (split (i, b)) = split (i, !b) := (heq (i, b)).symm
    have h2 : exch (split (i, !b)) = split (i, !(!b)) := (heq (i, !b)).symm
    rw [h1, h2]
    cases b <;> rfl
  · intro r hfix
    obtain ⟨⟨i, b⟩, rfl⟩ := hsurj r
    have h1 : split (i, !b) = split (i, b) := (heq (i, b)).trans hfix
    cases b with
    | false => exact hloc i h1.symm
    | true => exact hloc i h1

theorem pathFill_not_end_exchange_equivariant :
    ∀ exch : Fin 3 → Fin 3, ¬ EndExchangeEquivariant exch pathFill := by
  intro exch heq
  have e0 : (0 : Fin 3) = exch 1 := heq (false, true)
  have e2 : (2 : Fin 3) = exch 1 := heq (true, false)
  exact fin3_ne02 (e0.trans e2.symm)

def allFin3 : List (Fin 3) := [0, 1, 2]

structure Fin3MapTable where
  f0 : Fin 3
  f1 : Fin 3
  f2 : Fin 3
  deriving DecidableEq, Repr

def evalFin3Map (m : Fin3MapTable) (x : Fin 3) : Fin 3 :=
  if x = 0 then m.f0 else if x = 1 then m.f1 else m.f2

def allFin3Maps27 : List Fin3MapTable :=
  allFin3.foldr (fun a acc0 =>
    allFin3.foldr (fun b acc1 =>
      allFin3.foldr (fun c acc2 =>
        Fin3MapTable.mk a b c :: acc2) acc1) acc0) []

def isFin3FpfB (m : Fin3MapTable) : Bool :=
  allFin3.all (fun x => evalFin3Map m x != x)

def isFin3InvolutionB (m : Fin3MapTable) : Bool :=
  allFin3.all (fun x => evalFin3Map m (evalFin3Map m x) == x)

def isPathFillEquivariantB (m : Fin3MapTable) : Bool :=
  [(false, false), (false, true), (true, false), (true, true)].all (fun p =>
    pathFill (p.1, !p.2) == evalFin3Map m (pathFill p))

def rotFin3 (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 2 else 0

structure Fin3BoolSplit where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  deriving DecidableEq, Repr

def evalFin3Bool (s : Fin3BoolSplit) (x : Fin 3) : Bool :=
  if x = 0 then s.b0 else if x = 1 then s.b1 else s.b2

def allBools : List Bool := [false, true]

def allFin3BoolSplits8 : List Fin3BoolSplit :=
  allBools.foldr (fun a acc0 =>
    allBools.foldr (fun b acc1 =>
      allBools.foldr (fun c acc2 =>
        Fin3BoolSplit.mk a b c :: acc2) acc1) acc0) []

def isRot3EquivariantBoolSplitB (s : Fin3BoolSplit) : Bool :=
  allFin3.all (fun x => evalFin3Bool s (rotFin3 x) == !(evalFin3Bool s x))

theorem fin3_census_27_8_4_0 :
    allFin3Maps27.length = 27 ∧
    (allFin3Maps27.filter isFin3FpfB).length = 8 ∧
    (allFin3Maps27.filter isFin3InvolutionB).length = 4 ∧
    (allFin3Maps27.filter (fun m => isFin3FpfB m && isFin3InvolutionB m)).length = 0 ∧
    (allFin3Maps27.filter isPathFillEquivariantB).length = 0 ∧
    allFin3BoolSplits8.length = 8 ∧
    (allFin3BoolSplits8.filter isRot3EquivariantBoolSplitB).length = 0 := by
  decide

private theorem four_distinct_of_disjoint {X : Type} (fill : Pole Bool → X)
    (hl : LocallyDistinct fill) (ht : ¬ Touch fill) :
    fill (false, false) ≠ fill (false, true) ∧
    fill (false, false) ≠ fill (true, false) ∧
    fill (false, false) ≠ fill (true, true) ∧
    fill (false, true) ≠ fill (true, false) ∧
    fill (false, true) ≠ fill (true, true) ∧
    fill (true, false) ≠ fill (true, true) :=
  ⟨hl false,
   fun e => ht ⟨false, false, e⟩,
   fun e => ht ⟨false, true, e⟩,
   fun e => ht ⟨true, false, e⟩,
   fun e => ht ⟨true, true, e⟩,
   hl true⟩

private theorem fin0_no_four : ∀ a b c d : Fin 0,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :=
  fun a => Fin.elim0 a

private theorem fin1_no_four : ∀ a b c d : Fin 1,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

private theorem fin2_no_four : ∀ a b c d : Fin 2,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

private theorem fin3_no_four : ∀ a b c d : Fin 3,
    ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide

/-- Lower-bound helper (`LA2-08`): `Fin 0..3` non-existence requires only `LocallyDistinct`
and `¬ Touch`; `EndExchangeEquivariant` is consumed by the `4 -> 2` classification below. -/
private theorem no_disjoint_split_without_equivariance {R : Type}
    (hno : ∀ a b c d : R, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d))
    (split : Pole Bool → R) :
    ¬ (LocallyDistinct split ∧ ¬ Touch split) :=
  fun ⟨hloc, hnt⟩ =>
    hno (split (false, false)) (split (false, true))
      (split (true, false)) (split (true, true))
      (four_distinct_of_disjoint split hloc hnt)

private theorem no_disjoint_split_of_no_four {R : Type}
    (hno : ∀ a b c d : R, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d))
    (exch : R → R) (split : Pole Bool → R) :
    ¬ DisjointEquivariantSplit exch split :=
  fun hg => no_disjoint_split_without_equivariance hno split ⟨hg.1, hg.2.2⟩

def pairExch (q : Bool × Bool) : Bool × Bool :=
  (q.1, !q.2)

def pairSplit (p : Pole Bool) : Bool × Bool :=
  (p.1, p.2)

def splitWithReturn (ret : Bool) (p : Pole Bool) : Bool :=
  if p.1 then Bool.xor ret p.2 else p.2

def look2PoleFlip (p : Pole Bool) : Pole Bool :=
  if p.1 then (true, !p.2) else p

private theorem pole_forall (P : Pole Bool → Prop)
    (h00 : P (false, false)) (h01 : P (false, true))
    (h10 : P (true, false)) (h11 : P (true, true)) :
    ∀ p : Pole Bool, P p := by
  intro ⟨i, b⟩
  cases i <;> cases b
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem split_with_return_characterizes_anchored_four_to_two
    (split : Pole Bool → Bool) :
    (EndExchangeEquivariant Bool.not split ∧ split (false, false) = false) ↔
      ∃ ret : Bool, ∀ p : Pole Bool, split p = splitWithReturn ret p := by
  constructor
  · intro ⟨heq, h00⟩
    refine ⟨split (true, false), ?_⟩
    apply pole_forall
    · exact h00
    · have h01 : split (false, true) = !(split (false, false)) := heq (false, false)
      rw [h01, h00]
      rfl
    · cases h10 : split (true, false) <;> rfl
    · have h11 : split (true, true) = !(split (true, false)) := heq (true, false)
      rw [h11]
      cases split (true, false) <;> rfl
  · intro ⟨ret, hret⟩
    constructor
    · rintro ⟨i, b⟩
      change split (i, !b) = !(split (i, b))
      rw [hret (i, !b), hret (i, b)]
      cases i <;> cases b <;> cases ret <;> rfl
    · exact hret (false, false)

theorem look2_flip_swaps_return_copy_bit (ret : Bool) (p : Pole Bool) :
    splitWithReturn ret (look2PoleFlip p) = splitWithReturn (!ret) p := by
  rcases p with ⟨i, b⟩
  cases i <;> cases b <;> cases ret <;> rfl

def allPoles4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

structure PairSplitTable where
  v00 : Bool × Bool
  v01 : Bool × Bool
  v10 : Bool × Bool
  v11 : Bool × Bool
  deriving DecidableEq, Repr

def evalPairSplit (t : PairSplitTable) (p : Pole Bool) : Bool × Bool :=
  match p.1, p.2 with
  | false, false => t.v00
  | false, true => t.v01
  | true, false => t.v10
  | true, true => t.v11

def allPairSplits256 : List PairSplitTable :=
  allPoles4.foldr (fun a acc0 =>
    allPoles4.foldr (fun b acc1 =>
      allPoles4.foldr (fun c acc2 =>
        allPoles4.foldr (fun d acc3 =>
          PairSplitTable.mk a b c d :: acc3) acc2) acc1) acc0) []

def isPairEquivariantB (t : PairSplitTable) : Bool :=
  allPoles4.all (fun p => evalPairSplit t (p.1, !p.2) == pairExch (evalPairSplit t p))

def isPairDisjointB (t : PairSplitTable) : Bool :=
  allBools.all (fun a =>
    allBools.all (fun b => evalPairSplit t (false, a) != evalPairSplit t (true, b)))

theorem bool_pair_256_equivariant_census :
    allPairSplits256.length = 256 ∧
    (allPairSplits256.filter isPairEquivariantB).length = 16 ∧
    (allPairSplits256.filter (fun t => isPairEquivariantB t && isPairDisjointB t)).length = 8 ∧
    (allPairSplits256.filter (fun t => isPairEquivariantB t && !(isPairDisjointB t))).length = 8 := by
  decide

/-!
Task / Class / Cost for `bool_pair_split_report_minimal_four_to_two`:
- Task: end-exchange-equivariant split report separating opposite poles while keeping
  Look-1 and Look-2 disjoint (`DisjointEquivariantSplit`), paired with `4 -> 2`
  equivariant reduction onto `(Bool, not)` via explicit return-copy bit `ret : Bool`.
- Comparison class: finite report carriers `Fin 0`, `Fin 1`, `Fin 2`, `Fin 3`, and
  `Bool × Bool` (`|R| = 4`) equipped with endomap `exch : R → R`.
- Cost measure: carrier cardinality `|R| >= 4 = |Bool × Bool|` (`0` witnesses on
  `|R| <= 3`; `2` anchored `4 -> 2` `Bool` splitters indexed by `ret : Bool`).
-/
theorem bool_pair_split_report_minimal_four_to_two :
    (∀ (exch : Fin 0 → Fin 0) (split : Pole Bool → Fin 0),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 1 → Fin 1) (split : Pole Bool → Fin 1),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 2 → Fin 2) (split : Pole Bool → Fin 2),
      ¬ DisjointEquivariantSplit exch split) ∧
    (∀ (exch : Fin 3 → Fin 3) (split : Pole Bool → Fin 3),
      ¬ DisjointEquivariantSplit exch split) ∧
    DisjointEquivariantSplit pairExch pairSplit ∧
    (∀ q : Bool × Bool, pairExch (pairExch q) = q ∧ pairExch q ≠ q) ∧
    (∀ split : Pole Bool → Bool,
      (EndExchangeEquivariant Bool.not split ∧ split (false, false) = false) ↔
        ∃ ret : Bool, ∀ p : Pole Bool, split p = splitWithReturn ret p) ∧
    splitWithReturn false ≠ splitWithReturn true ∧
    (∀ ret : Bool,
      LocallyDistinct (splitWithReturn ret) ∧
      EndExchangeEquivariant Bool.not (splitWithReturn ret) ∧
      Touch (splitWithReturn ret)) := by
  refine ⟨no_disjoint_split_of_no_four fin0_no_four,
          no_disjoint_split_of_no_four fin1_no_four,
          no_disjoint_split_of_no_four fin2_no_four,
          no_disjoint_split_of_no_four fin3_no_four,
          ?_, ?_,
          split_with_return_characterizes_anchored_four_to_two,
          ?_, ?_⟩
  · refine ⟨?_, fun _ => rfl, ?_⟩
    · intro i h
      exact Bool.noConfusion (congrArg Prod.snd h)
    · intro ⟨a, b, h⟩
      exact Bool.noConfusion (congrArg Prod.fst h)
  · intro ⟨c, b⟩
    cases c <;> cases b <;> decide
  · intro h
    have h10 := congrFun h (true, false)
    exact Bool.noConfusion h10
  · intro ret
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i <;> cases ret <;> decide
    · exact ((split_with_return_characterizes_anchored_four_to_two (splitWithReturn ret)).mpr
        ⟨ret, fun _ => rfl⟩).1
    · exact ⟨ret, false, by cases ret <;> rfl⟩

-- ============================================================================
-- Section 3: Two-Look Rim Junction ("glowed" -> "haloed", CH-01 & DER-9167)
-- ============================================================================

inductive LexicalWord where
  | glowed
  | haloed
  | keepFirst
  | neither
  deriving DecidableEq, Repr

inductive ResponseChannel where
  | lexicalRevision (word : LexicalWord)
  | motorRecoil
  deriving DecidableEq, Repr

structure TwoLookRimJunction where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  localReading : LocalQuestion Bool → Prop

def observeRimJunction {X : Type} (fill : Pole Bool → X)
    (w1 w2 : LexicalWord) (verdict : Bool) : TwoLookRimJunction where
  look1Word := w1
  look2Word := w2
  verdict := verdict
  localReading := reading fill

theorem look1_to_look2_junction_inherits_obstruction_on_fixed_verdict :
    ∀ (w1 w2 : LexicalWord) (verdict : Bool),
      ¬ ∃ classify : TwoLookRimJunction → Prop,
          ∀ (X : Type) (fill : Pole Bool → X), LocallyDistinct fill →
            (classify (observeRimJunction fill w1 w2 verdict) ↔ Touch fill) := by
  intro w1 w2 verdict ⟨classify, hcorr⟩
  have hsameRead : reading pathFill = reading freshFill := by
    funext q
    exact propext
      ((reading_iff_answer path_has_one_junction.1 q).trans
        (reading_iff_answer disjoint_has_no_junction.1 q).symm)
  have hsameJunc :
      observeRimJunction pathFill w1 w2 verdict =
        observeRimJunction freshFill w1 w2 verdict :=
    congrArg (TwoLookRimJunction.mk w1 w2 verdict) hsameRead
  have htouchPath : Touch pathFill := ⟨true, false, rfl⟩
  have hyes : classify (observeRimJunction pathFill w1 w2 verdict) :=
    (hcorr (Fin 3) pathFill path_has_one_junction.1).mpr htouchPath
  rw [hsameJunc] at hyes
  exact disjoint_has_no_junction.2
    ((hcorr (Pole Bool) freshFill disjoint_has_no_junction.1).mp hyes)

def readingBool {X : Type} [DecidableEq X] (fill : Pole Bool → X)
    (q : LocalQuestion Bool) : Bool :=
  match q with
  | .same i a b => decide (fill (i, a) = fill (i, b))

structure DecidableRimObs where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  localBits : LocalQuestion Bool → Bool

def observeDecidableRim {X : Type} [DecidableEq X] (fill : Pole Bool → X) : DecidableRimObs :=
  ⟨.glowed, .haloed, true, readingBool fill⟩

def junctionHit (pred target : Bool) : Nat :=
  if pred = target then 1 else 0

def uncarriedPairScore (classify : DecidableRimObs → Bool) : Nat :=
  junctionHit (classify (observeDecidableRim pathFill)) true +
  junctionHit (classify (observeDecidableRim freshFill)) false

def carriedPairScore (classify : DecidableRimObs × Bool → Bool) : Nat :=
  junctionHit (classify (observeDecidableRim pathFill, true)) true +
  junctionHit (classify (observeDecidableRim freshFill, false)) false

/-- Scope note (`LA2-09`): `observeDecidableRim pathFill = observeDecidableRim freshFill`, so
every `DecidableRimObs → Bool` classifier achieves `uncarriedPairScore = 1`, whereas
`carriedPairScore Prod.snd = 2` reads the externally supplied carried bit in `DecidableRimObs × Bool`
(a classifier reading `Prod.fst` collapses back to `1`). -/
theorem two_look_junction_uncurried_half_score_vs_carried_locus :
    (∀ classify : DecidableRimObs → Bool, uncarriedPairScore classify = 1) ∧
    (∀ classify : DecidableRimObs → Bool, carriedPairScore (fun x => classify x.1) = 1) ∧
    carriedPairScore Prod.snd = 2 := by
  refine ⟨?_, ?_, rfl⟩
  · intro classify
    have hbits : readingBool pathFill = readingBool freshFill := by
      funext q
      cases q with
      | same i a b =>
          cases i <;> cases a <;> cases b <;> rfl
    have hobs : observeDecidableRim pathFill = observeDecidableRim freshFill :=
      congrArg (DecidableRimObs.mk .glowed .haloed true) hbits
    unfold uncarriedPairScore
    rw [← hobs]
    cases classify (observeDecidableRim pathFill) <;> rfl
  · intro classify
    have hbits : readingBool pathFill = readingBool freshFill := by
      funext q
      cases q with
      | same i a b =>
          cases i <;> cases a <;> cases b <;> rfl
    have hobs : observeDecidableRim pathFill = observeDecidableRim freshFill :=
      congrArg (DecidableRimObs.mk .glowed .haloed true) hbits
    unfold carriedPairScore
    dsimp
    rw [← hobs]
    cases classify (observeDecidableRim pathFill) <;> rfl

inductive LookAccessMode where
  | liveEdge
  | occludedReplay
  deriving DecidableEq, Repr

/-- `bodilyPostureShift` is an intentional nuisance-control field (`LA2-10`), verified
non-interfering with `stepRimLexical` and `readoutRimRevised` below (`verdict` records
whether the live-edge lexical transition occurred). -/
structure RimCue where
  access : LookAccessMode
  bodilyPostureShift : Bool
  deriving DecidableEq, Repr

structure RimEpisodeState where
  look1Word : LexicalWord
  look2Word : LexicalWord
  verdict : Bool
  deriving DecidableEq, Repr

def stepRimLexical (cue : RimCue) (s : RimEpisodeState) : RimEpisodeState :=
  match cue.access with
  | .liveEdge =>
      match s.look1Word with
      | .glowed => { s with look2Word := .haloed, verdict := true }
      | _ => s
  | .occludedReplay => s

def readoutRimRevised (s : RimEpisodeState) : Bool :=
  s.look1Word != s.look2Word

theorem rim_live_access_vs_occluded_replay_and_motor_recoil_separation :
    ResponseChannel.lexicalRevision .haloed ≠ ResponseChannel.motorRecoil ∧
    (∀ (access : LookAccessMode) (s : RimEpisodeState),
      stepRimLexical ⟨access, false⟩ s = stepRimLexical ⟨access, true⟩ s) ∧
    readoutRimRevised (stepRimLexical ⟨.liveEdge, false⟩ ⟨.glowed, .glowed, false⟩) = true ∧
    readoutRimRevised (stepRimLexical ⟨.occludedReplay, false⟩ ⟨.glowed, .glowed, false⟩) = false := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  intro access s
  rfl

-- ============================================================================
-- Section 4: UM-02 Continuing-Correction Gate vs Static Homeostat & DER-16412
-- ============================================================================

inductive GateMode where
  | direct
  | inverted
  | faultZ
  deriving DecidableEq, Repr

abbrev PacketPolicy := Bool → Bool → Bool

def evalGateMode : GateMode → PacketPolicy
  | .direct, x, _ => x
  | .inverted, x, _ => !x
  | .faultZ, _, z => z

def warrantResponsiveB (f : PacketPolicy) : Bool :=
  allPoles4.all (fun p => f (!p.1) p.2 == !(f p.1 p.2))

def flagInvariantB (f : PacketPolicy) : Bool :=
  allPoles4.all (fun p => f p.1 (!p.2) == f p.1 p.2)

def anchoredAtZeroB (f : PacketPolicy) : Bool :=
  f false false == false

def policyRow4 (f : PacketPolicy) : List Bool :=
  [f false false, f false true, f true false, f true true]

def regimeMatchHit (row : List Bool) (m : GateMode) : Nat :=
  if row = policyRow4 (evalGateMode m) then 1 else 0

def threeRegimeScore (row : List Bool) : Nat :=
  regimeMatchHit row .direct + regimeMatchHit row .inverted + regimeMatchHit row .faultZ

private theorem four_bit_row_score_le_one :
    ∀ a b c d : Bool, threeRegimeScore [a, b, c, d] ≤ 1
  | false, false, false, false => by decide
  | false, false, false, true => by decide
  | false, false, true, false => by decide
  | false, false, true, true => by decide
  | false, true, false, false => by decide
  | false, true, false, true => by decide
  | false, true, true, false => by decide
  | false, true, true, true => by decide
  | true, false, false, false => by decide
  | true, false, false, true => by decide
  | true, false, true, false => by decide
  | true, false, true, true => by decide
  | true, true, false, false => by decide
  | true, true, false, true => by decide
  | true, true, true, false => by decide
  | true, true, true, true => by decide

def probeActiveGate (oracle : PacketPolicy) : GateMode :=
  match oracle true false, oracle true true with
  | true, true => .direct
  | false, false => .inverted
  | false, true => .faultZ
  | true, false => .direct

def continuingCorrectedPolicy (oracle : PacketPolicy) : PacketPolicy :=
  evalGateMode (probeActiveGate oracle)

inductive ControllerState where
  | active (rho selfTag : GateMode)
  | halted (tag : GateMode)
  deriving DecidableEq, Repr

inductive ControllerEvent where
  | perturb (target : GateMode)
  | selfAudit
  | halt
  deriving DecidableEq, Repr

def stepContinuingController (ev : ControllerEvent) (s : ControllerState) : ControllerState :=
  match s with
  | .halted tag => .halted tag
  | .active rho selfTag =>
      match ev with
      | .perturb target => .active target selfTag
      | .selfAudit => .active rho (probeActiveGate (evalGateMode rho))
      | .halt => .halted selfTag

def readoutSelfTag : ControllerState → Option GateMode
  | .active _ selfTag => some selfTag
  | .halted _ => none

def constHaltedSim (tag : GateMode) (_ : ControllerState) : ControllerState :=
  .halted tag

/-!
Task / Class / Score for `continuing_correction_gate_separates_from_static_homeostat` (`UM-02` vs `DER-16412`):
- Task: satisfy warrant-gated 4-packet local revision at `.direct`, identify the active
  known policy in `{.direct, .inverted, .faultZ}` in 2 queries under fixed
  `announcedCmd = .direct`, and avoid absorbing-halt collapse (`DER-16412`).
- Scope note: `selfAudit` alone updates `selfTag` while leaving `rho` in place; post-audit
  policy restoration against a varying external warrant requires an explicit repair step
  (`repairFromAudit` below), and open-ended correction beyond a finite known-policy table
  remains open.
- Comparison class: gate-blind static homeostats / open-loop command-ID copiers
  `GateMode → PacketPolicy` receiving only `announcedCmd = .direct` vs the 2-query
  `probeActiveGate` identifier.
- Score measure: exact 4-packet policy-identification matches out of `3` (`<= 1` for every
  gate-blind homeostat/copier vs `3` for `continuingCorrectedPolicy`, while `constHaltedSim`
  yields distinct absorbing halted simulations `.halted .direct ≠ .halted .inverted`).
-/
theorem continuing_correction_gate_separates_from_static_homeostat :
    (warrantResponsiveB (evalGateMode .direct) = true ∧
      flagInvariantB (evalGateMode .direct) = true ∧
      anchoredAtZeroB (evalGateMode .direct) = true) ∧
    warrantResponsiveB (evalGateMode .faultZ) = false ∧
    (∀ staticOrCopier : GateMode → PacketPolicy,
      threeRegimeScore (policyRow4 (staticOrCopier .direct)) ≤ 1) ∧
    (∀ m : GateMode, probeActiveGate (evalGateMode m) = m) ∧
    (regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .direct))) .direct +
      regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .inverted))) .inverted +
      regimeMatchHit (policyRow4 (continuingCorrectedPolicy (evalGateMode .faultZ))) .faultZ = 3) ∧
    constHaltedSim .direct (.active .direct .direct) ≠
      constHaltedSim .inverted (.active .direct .direct) ∧
    (∀ (tag : GateMode) (ev : ControllerEvent) (s : ControllerState),
      constHaltedSim tag (stepContinuingController ev s) =
        stepContinuingController ev (constHaltedSim tag s)) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          by decide,
          ?_,
          ?_,
          by decide,
          by decide,
          ?_⟩
  · intro staticOrCopier
    let f := staticOrCopier .direct
    exact four_bit_row_score_le_one
      (f false false) (f false true) (f true false) (f true true)
  · intro m
    cases m <;> rfl
  · intro tag ev s
    rfl

def evalActiveControllerPacket (s : ControllerState) (x z : Bool) : Option Bool :=
  match s with
  | .active rho _ => some (evalGateMode rho x z)
  | .halted _ => none

def externalWarrantVerdict (targetPol x : Bool) : Bool :=
  Bool.xor targetPol x

theorem self_audit_identifies_faultZ_without_repairing_active_policy :
    let sFault := ControllerState.active .faultZ .direct
    let sAudited := stepContinuingController .selfAudit sFault
    readoutSelfTag sAudited = some .faultZ ∧
    sAudited = .active .faultZ .faultZ ∧
    evalActiveControllerPacket sAudited true false = some false ∧
    externalWarrantVerdict false true = true ∧
    evalActiveControllerPacket sAudited true false ≠ some (externalWarrantVerdict false true) ∧
    evalActiveControllerPacket sAudited false false ≠ some (externalWarrantVerdict true false) := by
  decide

/-- Scope note (`LA2-11`): `RepairAct` intentionally restricts the comparison class to the `4`
relative/non-reset permutations `{keep, flipPol, swapWire, swapWireFlipPol}` over the
3-mode family `{.direct, .inverted, .faultZ}` classified by `probeActiveGate` (if constant
reset actions `resetDirect`/`resetInverted` were admitted, an audit-blind policy reading
`targetPol` could score `24/24`). -/
inductive RepairAct where
  | keep
  | flipPol
  | swapWire
  | swapWireFlipPol
  deriving DecidableEq, Repr

def applyRepairAct : RepairAct → GateMode → GateMode
  | .keep, m => m
  | .flipPol, .direct => .inverted
  | .flipPol, .inverted => .direct
  | .flipPol, .faultZ => .faultZ
  | .swapWire, .faultZ => .direct
  | .swapWire, .direct => .faultZ
  | .swapWire, .inverted => .faultZ
  | .swapWireFlipPol, .faultZ => .inverted
  | .swapWireFlipPol, .direct => .faultZ
  | .swapWireFlipPol, .inverted => .faultZ

def selectRepairFromTag : GateMode → Bool → RepairAct
  | .direct, false => .keep
  | .direct, true => .flipPol
  | .inverted, false => .flipPol
  | .inverted, true => .keep
  | .faultZ, false => .swapWire
  | .faultZ, true => .swapWireFlipPol

def repairFromAudit (targetPol : Bool) (s : ControllerState) : ControllerState :=
  match s with
  | .halted tag => .halted tag
  | .active rho selfTag =>
      let targetMode := if targetPol then GateMode.inverted else .direct
      .active (applyRepairAct (selectRepairFromTag selfTag targetPol) rho) targetMode

def allGateModes3 : List GateMode := [.direct, .inverted, .faultZ]

def boolHit (actual expected : Bool) : Nat :=
  if actual = expected then 1 else 0

def sumOverGrid24 (policyFor : GateMode → Bool → PacketPolicy) : Nat :=
  allGateModes3.foldl (fun accRho rho =>
    allBools.foldl (fun accPol targetPol =>
      allPoles4.foldl (fun accPkt p =>
        accPkt + boolHit (policyFor rho targetPol p.1 p.2)
          (externalWarrantVerdict targetPol p.1)) accPol) accRho) 0

def alwaysDirectGridScore24 : Nat :=
  sumOverGrid24 (fun _ _ x _ => x)

def unrepairedSelfAuditGridScore24 : Nat :=
  sumOverGrid24 (fun rho _ x z =>
    match stepContinuingController .selfAudit (.active rho .direct) with
    | .active r _ => evalGateMode r x z
    | .halted _ => false)

def auditBlindRepairGridScore24 (actFalse actTrue : RepairAct) : Nat :=
  sumOverGrid24 (fun rho targetPol x z =>
    let act := if targetPol then actTrue else actFalse
    evalGateMode (applyRepairAct act rho) x z)

def repairedAfterAuditGridScore24 : Nat :=
  sumOverGrid24 (fun rho targetPol x z =>
    match repairFromAudit targetPol (stepContinuingController .selfAudit (.active rho .direct)) with
    | .active r _ => evalGateMode r x z
    | .halted _ => false)

/-!
Task / Class / Score for `repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant`:
- Task: match the independent external warrant `externalWarrantVerdict targetPol x = targetPol xor x`
  across all `3 x 2 x 4 = 24` joint `(rho, targetPol, (x, z))` trials after unannounced
  gate perturbations `rho in {.direct, .inverted, .faultZ}` and varying trial warrant `targetPol in Bool`.
- Comparison classes: (1) memoryless / always-`direct` baseline `(x, _z) -> x`;
  (2) un-repaired `selfAudit`-only execution (`stepContinuingController .selfAudit` without `repairFromAudit`);
  (3) all `16` audit-blind relative repair policies `Bool -> RepairAct` ignoring `selfTag`; and
  (4) closed-loop `selfAudit -> repairFromAudit targetPol` over the 3-policy family.
- Score measure: exact warranted packet hits out of `24` (`12/24` for always-`direct`,
  `12/24` for un-repaired `selfAudit`, `<= 16/24` for every audit-blind relative repair policy,
  and `24/24` for `selfAudit -> repairFromAudit`).
-/
theorem repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant :
    alwaysDirectGridScore24 = 12 ∧
    alwaysDirectGridScore24 < 24 ∧
    unrepairedSelfAuditGridScore24 = 12 ∧
    unrepairedSelfAuditGridScore24 < 24 ∧
    (∀ actFalse actTrue : RepairAct, auditBlindRepairGridScore24 actFalse actTrue ≤ 16) ∧
    repairedAfterAuditGridScore24 = 24 ∧
    (∀ (rho : GateMode) (targetPol x z : Bool),
      evalActiveControllerPacket
        (repairFromAudit targetPol (stepContinuingController .selfAudit (.active rho .direct))) x z =
          some (externalWarrantVerdict targetPol x)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro actFalse actTrue
    cases actFalse <;> cases actTrue <;> decide
  · intro rho targetPol x z
    cases rho <;> cases targetPol <;> cases x <;> cases z <;> rfl

-- ============================================================================
-- Section 5: U × Bool Dark-Copy Product-Lift Invariance & Coupling Boundary
-- ============================================================================

def runTrace {I U O : Type} (step : I → U → U) (readout : U → O) :
    List I → U → List O
  | [], u => [readout u]
  | i :: rest, u => readout u :: runTrace step readout rest (step i u)

def liftProductStep {I U : Type} (step : I → U → U)
    (i : I) (ub : U × Bool) : U × Bool :=
  (step i ub.1, ub.2)

def liftProductReadout {U O : Type} (readout : U → O)
    (ub : U × Bool) : O :=
  readout ub.1

theorem lifted_trace_projects_to_base {I U O : Type}
    (step : I → U → U) (readout : U → O) :
    ∀ (inputs : List I) (u : U) (e : Bool),
      runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, e) =
        runTrace step readout inputs u
  | [], _, _ => rfl
  | i :: rest, u, e =>
      congrArg (List.cons (readout u))
        (lifted_trace_projects_to_base step readout rest (step i u) e)

theorem two_look_junction_dark_copy_product_invariant :
    (∀ {I U O : Type} (step : I → U → U) (readout : U → O) (inputs : List I) (u : U),
      runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, false) =
        runTrace (liftProductStep step) (liftProductReadout readout) inputs (u, true)) ∧
    (∀ (cues : List RimCue) (s : RimEpisodeState),
      runTrace (liftProductStep stepRimLexical) (liftProductReadout readoutRimRevised)
        cues (s, false) =
      runTrace (liftProductStep stepRimLexical) (liftProductReadout readoutRimRevised)
        cues (s, true)) ∧
    (∀ (evs : List ControllerEvent) (s : ControllerState),
      runTrace (liftProductStep stepContinuingController) (liftProductReadout readoutSelfTag)
        evs (s, false) =
      runTrace (liftProductStep stepContinuingController) (liftProductReadout readoutSelfTag)
        evs (s, true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I U O step readout inputs u
    exact (lifted_trace_projects_to_base step readout inputs u false).trans
      (lifted_trace_projects_to_base step readout inputs u true).symm
  · intro cues s
    exact (lifted_trace_projects_to_base stepRimLexical readoutRimRevised cues s false).trans
      (lifted_trace_projects_to_base stepRimLexical readoutRimRevised cues s true).symm
  · intro evs s
    exact (lifted_trace_projects_to_base stepContinuingController readoutSelfTag evs s false).trans
      (lifted_trace_projects_to_base stepContinuingController readoutSelfTag evs s true).symm

def bitCoupledReadout {U O : Type} (readout : U → O) (ub : U × Bool) : O × Bool :=
  (readout ub.1, ub.2)

def headCopyBit {O : Type} : List (O × Bool) → Bool
  | [] => false
  | (_, e) :: _ => e

theorem bit_coupled_readout_breaks_dark_copy_parity
    {I U O : Type} (step : I → U → U) (readout : U → O)
    (inputs : List I) (u : U) :
    runTrace (liftProductStep step) (bitCoupledReadout readout) inputs (u, false) ≠
      runTrace (liftProductStep step) (bitCoupledReadout readout) inputs (u, true) := by
  intro h
  cases inputs with
  | nil => exact Bool.noConfusion (congrArg headCopyBit h)
  | cons _ _ => exact Bool.noConfusion (congrArg headCopyBit h)

end Chalmers.ContinuingCorrectionJunction

#print axioms Chalmers.ContinuingCorrectionJunction.local_identity_iff
#print axioms Chalmers.ContinuingCorrectionJunction.reading_iff_answer
#print axioms Chalmers.ContinuingCorrectionJunction.path_has_one_junction
#print axioms Chalmers.ContinuingCorrectionJunction.disjoint_has_no_junction
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_no_fixed_point_free_involution
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_no_surjective_equivariant_split
#print axioms Chalmers.ContinuingCorrectionJunction.pathFill_not_end_exchange_equivariant
#print axioms Chalmers.ContinuingCorrectionJunction.fin3_census_27_8_4_0
#print axioms Chalmers.ContinuingCorrectionJunction.split_with_return_characterizes_anchored_four_to_two
#print axioms Chalmers.ContinuingCorrectionJunction.look2_flip_swaps_return_copy_bit
#print axioms Chalmers.ContinuingCorrectionJunction.bool_pair_256_equivariant_census
#print axioms Chalmers.ContinuingCorrectionJunction.bool_pair_split_report_minimal_four_to_two
#print axioms Chalmers.ContinuingCorrectionJunction.look1_to_look2_junction_inherits_obstruction_on_fixed_verdict
#print axioms Chalmers.ContinuingCorrectionJunction.two_look_junction_uncurried_half_score_vs_carried_locus
#print axioms Chalmers.ContinuingCorrectionJunction.rim_live_access_vs_occluded_replay_and_motor_recoil_separation
#print axioms Chalmers.ContinuingCorrectionJunction.continuing_correction_gate_separates_from_static_homeostat
#print axioms Chalmers.ContinuingCorrectionJunction.self_audit_identifies_faultZ_without_repairing_active_policy
#print axioms Chalmers.ContinuingCorrectionJunction.repair_from_audit_beats_always_direct_and_audit_blind_on_varied_warrant
#print axioms Chalmers.ContinuingCorrectionJunction.lifted_trace_projects_to_base
#print axioms Chalmers.ContinuingCorrectionJunction.two_look_junction_dark_copy_product_invariant
#print axioms Chalmers.ContinuingCorrectionJunction.bit_coupled_readout_breaks_dark_copy_parity
