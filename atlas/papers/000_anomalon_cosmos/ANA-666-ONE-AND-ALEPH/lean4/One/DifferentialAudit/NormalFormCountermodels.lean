import Init

/-!
# ANA-666 differential audit, worker C — standalone counterexamples/theorems
AuthorityEffect: None. GenesisEffect: None. Do NOT push (per task).
Lean 4.33.0 core only (`import Init`). No Mathlib, no sorry, no new axioms,
no floats. Exact Rat/Int/Nat only.

Definitions in §D are copied (renamed namespace only) from the N1 module in
`~/workspace/user/files/gemini.md` lines 110–191 (RREF) and 336–590
(Boolean union, Nat semiring saturation), so the countermodels apply to the
audited definitions themselves, not to paraphrases.
-/
set_option autoImplicit false

namespace AuditC

/-! ## D1. RREF certificate structure (gemini.md N1, verbatim shapes) -/

abbrev ExactQ := Rat
abbrev Mat := List (List ExactQ)

def swapRows (M : Mat) (i j : Nat) : Mat :=
  match M[i]?, M[j]? with
  | some ri, some rj => (M.set i rj).set j ri
  | _, _ => M

def scaleRow (M : Mat) (i : Nat) (c : ExactQ) : Mat :=
  match M[i]? with
  | none => M
  | some row => M.set i (row.map (fun x => c * x))

def addScaleRow (M : Mat) (i j : Nat) (c : ExactQ) : Mat :=
  match M[i]?, M[j]? with
  | some ri, some rj =>
      M.set i (List.zipWith (fun x y => x + c * y) ri rj)
  | _, _ => M

inductive RowStep : Mat → Mat → Prop where
  | swap (M : Mat) (i j : Nat) : RowStep M (swapRows M i j)
  | scale (M : Mat) (i : Nat) (c : ExactQ) (hc : c ≠ 0) :
      RowStep M (scaleRow M i c)
  | add (M : Mat) (i j : Nat) (c : ExactQ) (hij : i ≠ j) :
      RowStep M (addScaleRow M i j c)

inductive RowEquivalent : Mat → Mat → Prop where
  | refl (M : Mat) : RowEquivalent M M
  | step {M N : Mat} : RowStep M N → RowEquivalent M N
  | symm {M N : Mat} : RowEquivalent M N → RowEquivalent N M
  | trans {M N K : Mat} :
      RowEquivalent M N → RowEquivalent N K → RowEquivalent M K

def pivotFrom (k : Nat) : List ExactQ → Option Nat
  | [] => none
  | q :: qs => if q = 0 then pivotFrom (k + 1) qs else some k

def rowPivot? (row : List ExactQ) : Option Nat := pivotFrom 0 row

def OrderedPivots : List (Option Nat) → Prop
  | [] => True
  | none :: os => ∀ o, o ∈ os → o = none
  | some p :: os =>
      (∀ q, (some q) ∈ os → p < q) ∧ OrderedPivots os

def RREFShape (M : Mat) : Prop :=
  OrderedPivots (M.map rowPivot?) ∧
  (∀ row, row ∈ M → ∀ p, rowPivot? row = some p →
    row[p]? = some 1) ∧
  (∀ row other p,
    row ∈ M → other ∈ M → rowPivot? row = some p →
    other ≠ row → (other[p]?).getD 0 = 0)

structure RREFCert (source : Mat) (width : Nat) where
  result : Mat
  derivation : RowEquivalent source result
  shape : RREFShape result
  sourceWidth : ∀ row, row ∈ source → row.length = width
  resultWidth : ∀ row, row ∈ result → row.length = width

/-- GAP: `RowStep.add` on ragged rows truncates via `zipWith`.
`[[1,2],[1]] → [[2],[1]]`: a coordinate is destroyed, yet
`RowEquivalent` (symmetric closure by fiat) declares the pair equivalent
in both directions. So `RowEquivalent` alone does NOT preserve width,
rectangularity, or row space; those need the endpoint width fields plus
an invariant proof that the certificate structure does not contain. -/
theorem ragged_add_truncates :
    RowStep [[1, 2], [1]] [[2], [1]] ∧
    RowEquivalent [[1, 2], [1]] [[2], [1]] ∧
    RowEquivalent [[2], [1]] [[1, 2], [1]] := by
  have h : addScaleRow [[1, 2], [1]] 0 1 1 = [[2], [1]] := by decide +kernel
  refine ⟨h ▸ RowStep.add _ 0 1 1 (by decide), ?_, ?_⟩
  · exact RowEquivalent.step (h ▸ RowStep.add _ 0 1 1 (by decide))
  · exact RowEquivalent.symm
      (RowEquivalent.step (h ▸ RowStep.add _ 0 1 1 (by decide)))

/-- GAP: out-of-range indices are silent identity steps. A derivation may
contain arbitrarily many junk steps; indices are not checked against the
matrix, so the derivation is neither canonical nor length-bounded. -/
theorem oob_steps_are_identity (M : Mat) (c : ExactQ) :
    swapRows M (M.length + 5) (M.length + 9) = M ∧
    scaleRow M (M.length + 5) c = M ∧
    addScaleRow M (M.length + 5) 0 c = M := by
  have h1 : M[M.length + 5]? = none := by
    apply List.getElem?_eq_none_iff.mpr; omega
  have h2 : M[M.length + 9]? = none := by
    apply List.getElem?_eq_none_iff.mpr; omega
  simp only [swapRows, scaleRow, addScaleRow, h1, h2, and_self_iff]

/-- The nonzero-scaling hypothesis is load-bearing: the bare function
`scaleRow` by 0 sends the RREF `[[1]]` to the RREF `[[0]]`. -/
theorem scale_by_zero_would_collapse :
    scaleRow [[1]] 0 0 = [[0]] ∧ RREFShape [[1]] ∧ RREFShape [[0]] := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;>
    simp [RREFShape, OrderedPivots, rowPivot?, pivotFrom]
    <;> intro row other p hr ho hp hne
    <;> cases hr <;> cases ho <;> simp_all [pivotFrom] <;> subst hp <;> simp

/-- The `i ≠ j` hypothesis is load-bearing: self-addition with `c = -1`
annihilates a row. -/
theorem self_add_would_annihilate :
    addScaleRow [[1]] 0 0 (-1) = [[0]] := by decide +kernel

/-- GAP: `RREFShape` alone does not enforce rectangularity, and the
clean-column clause is vacuous for a short row: `(other.get? p).getD 0`
defaults to 0 when the entry does not exist. `[[1,1],[]]` has the shape
but is ragged. Only `RREFCert.resultWidth` excludes this. -/
theorem shape_admits_ragged : RREFShape [[1, 1], []] := by
  simp [RREFShape, OrderedPivots, rowPivot?, pivotFrom]
    <;> intro row other p hr ho hp hne
    <;> cases hr <;> cases ho <;> simp_all [pivotFrom] <;> subst hp <;> simp

/-- GAP: shape alone does not determine the result — row count is free
(zero rows may be appended), so uniqueness needs row-count preservation
plus row-space invariance, neither stated in the certificate. -/
theorem shape_not_unique_rowcount :
    RREFShape [[1, 0]] ∧ RREFShape [[1, 0], [0, 0]] ∧
    ([[1, 0]] : Mat) ≠ [[1, 0], [0, 0]] := by
  refine ⟨?_, ?_, by decide +kernel⟩ <;>
    simp [RREFShape, OrderedPivots, rowPivot?, pivotFrom]
    <;> intro row other p hr ho hp hne
    <;> cases hr <;> cases ho <;> simp_all [pivotFrom] <;> subst hp <;> simp

/-- GAP: shape + same dimensions still does not determine the result;
the derivation/row-space link is essential and unproved as a uniqueness
theorem in the audited module. -/
theorem shape_not_unique_same_dims :
    RREFShape [[1, 0]] ∧ RREFShape [[0, 1]] ∧
    ([[1, 0]] : Mat) ≠ [[0, 1]] := by
  refine ⟨?_, ?_, by decide +kernel⟩ <;>
    simp [RREFShape, OrderedPivots, rowPivot?, pivotFrom]
    <;> intro row other p hr ho hp hne
    <;> cases hr <;> cases ho <;> simp_all [pivotFrom] <;> subst hp <;> simp

/-- STRENGTHEN (missing lemma, easy): every step preserves row count.
This is derivable but is not in the certificate structure. -/
theorem rowStep_length {M N : Mat} (h : RowStep M N) :
    N.length = M.length := by
  cases h with
  | swap i j =>
      simp only [swapRows]
      split <;> simp [List.length_set]
  | scale i c hc =>
      simp only [scaleRow]
      split <;> simp [List.length_set]
  | add i j c hij =>
      simp only [addScaleRow]
      split <;> simp [List.length_set]

theorem rowEquivalent_length {M N : Mat} (h : RowEquivalent M N) :
    N.length = M.length := by
  induction h with
  | refl M => rfl
  | step h => exact rowStep_length h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih2.trans ih1

/-! ## D2. Boolean union closure (gemini.md N1, verbatim shapes) -/

inductive UExp (width : Nat) (A : List (List Bool)) where
  | empty : UExp width A
  | gen (u : List Bool) (hu : u ∈ A) : UExp width A
  | union (e f : UExp width A) : UExp width A

def evalU {width : Nat} {A : List (List Bool)} : UExp width A → List Bool
  | .empty => List.replicate width false
  | .gen u _ => u
  | .union e f =>
      List.zipWith (fun x y => x || y) (evalU e) (evalU f)

def InU (width : Nat) (A : List (List Bool)) (u : List Bool) : Prop :=
  ∃ e : UExp width A, evalU e = u

/-- GAP: `InU width A` does not confine members to length `width`.
A short generator is admitted as-is, and union with the width-2 empty
vector truncates to length 1 via `zipWith`. `FirstNF.booleanWidth`
constrains generators at bundle level, but no theorem connects it to
`InU` membership length; the closure as defined is not closed inside
the width-`width` Boolean vectors. -/
theorem inU_width_leak :
    InU 2 [[true]] [true] ∧ ([true] : List Bool).length ≠ 2 ∧
    evalU (UExp.union (UExp.empty (width := 2) (A := [[true]]))
      (UExp.gen [true] (by simp))) = [true] := by
  refine ⟨⟨UExp.gen [true] (by simp), rfl⟩, by decide, rfl⟩

/-- Union closure is not a Boolean algebra: no complement. From the
single generator `[false]` at width 1, `[true]` is unreachable
(every expression evaluates to `[false]`). -/
theorem inU_no_complement : ¬ InU 1 [[false]] [true] := by
  rintro ⟨e, he⟩
  have : ∀ e : UExp 1 [[false]], evalU e = [false] := by
    intro e
    induction e with
    | empty => rfl
    | gen u hu =>
        simp at hu; subst hu; rfl
    | union e f ihe ihf => simp [evalU, ihe, ihf]
  rw [this e] at he
  exact absurd he (by decide)

/-! ## D3. Positive Nat semiring + target-capped saturation -/

/-- GENERALIZE: the clipping compatibility for multiplication holds for
ALL tops, including `t = 0`; gemini.md's `min_mul_min` assumes `0 < t`
unnecessarily. Hence `TopPos` is not needed for `beval_clip`, and in a
`NegCert` it is already implied by `target_box` (`x < t → 0 < t`). -/
theorem min_mul_min_all (t x y : Nat) :
    min t (min t x * min t y) = min t (x * y) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    by_cases hx : x < t
    · have hmx : min t x = x := Nat.min_eq_right (Nat.le_of_lt hx)
      by_cases hy : y < t
      · have hmy : min t y = y := Nat.min_eq_right (Nat.le_of_lt hy)
        simp [hmx, hmy]
      · have hty : t ≤ y := Nat.le_of_not_gt hy
        have hmy : min t y = t := Nat.min_eq_left hty
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
          have hleft : t ≤ x * t := Nat.le_mul_of_pos_left t hx1
          have hright : t ≤ x * y :=
            Nat.le_trans hty (Nat.le_mul_of_pos_left y hx1)
          rw [hmx, hmy, Nat.min_eq_left hleft, Nat.min_eq_left hright]
    · have htx : t ≤ x := Nat.le_of_not_gt hx
      have hmx : min t x = t := Nat.min_eq_left htx
      by_cases hy : y < t
      · have hmy : min t y = y := Nat.min_eq_right (Nat.le_of_lt hy)
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
          have hleft : t ≤ t * y := Nat.le_mul_of_pos_right t hy1
          have hright : t ≤ x * y :=
            Nat.le_trans htx (Nat.le_mul_of_pos_right x hy1)
          rw [hmx, hmy, Nat.min_eq_left hleft, Nat.min_eq_left hright]
      · have hty : t ≤ y := Nat.le_of_not_gt hy
        have hmy : min t y = t := Nat.min_eq_left hty
        have hy1 : 1 ≤ y := Nat.le_trans ht1 hty
        have hleft : t ≤ t * t := Nat.le_mul_of_pos_right t ht1
        have hright : t ≤ x * y :=
          Nat.le_trans htx (Nat.le_mul_of_pos_right x hy1)
        rw [hmx, hmy, Nat.min_eq_left hleft, Nat.min_eq_left hright]

theorem min_add_min_all (t x y : Nat) :
    min t (min t x + min t y) = min t (x + y) := by omega

/-- Positivity is essential: clipping does NOT commute with subtraction.
`min 3 (5-4) = 1` but `min 3 5 - min 3 4 = 0`. The semiring fragment
(no subtraction/division) is exactly where saturation is sound. -/
theorem clip_sub_fails :
    min 3 (5 - 4) ≠ min 3 5 - min 3 4 := by decide

/-- Overflow is not absorbing: a saturated value times zero re-enters
the box at 0. This is why overflow expressions must be retained as
saturated values, not discarded (gemini.md trap), and also why a
saturated coordinate carries no "was overflow" flag. -/
theorem saturated_times_zero (t : Nat) : min t (min t (t + 1) * 0) = 0 := by
  simp

/-- Boundary incompleteness of negative certificates, scalar form:
a target AT the top (`target = t`) can never carry a `NegCert`, because
`target_box` demands strict `target < t` — regardless of reachability.
The saturated value `t` is indistinguishable from overflow. -/
theorem no_negcert_at_top {t target : Nat} (h : target = t) :
    ¬ (target < t) := by omega

/-- A zero top admits no in-box target at all. -/
theorem no_inbox_zero_top (x : Nat) : ¬ (x < 0) := Nat.not_lt_zero x

/-! ## E. Below Mark: forced vs sufficient vs primitive vs host -/

/-- Unary term grammar over two inputs: the `noPair` content.
Every term depends on at most one input, by induction on the grammar.
This is a statement about THIS signature (unary L/F only, no binary
constructor, no constants/diagonal); it does not by itself establish
independence of any four proposed sub-Mark mechanisms. -/
inductive UTerm where
  | var0 : UTerm
  | var1 : UTerm
  | lift : UTerm → UTerm
  | forget : UTerm → UTerm

def UTerm.eval {X : Type} (L F : X → X) : UTerm → X → X → X
  | .var0, x, _ => x
  | .var1, _, y => y
  | .lift t, x, y => L (t.eval L F x y)
  | .forget t, x, y => F (t.eval L F x y)

theorem uterm_depends_one {X : Type} (L F : X → X) (t : UTerm) :
    (∀ x y y', t.eval L F x y = t.eval L F x y') ∨
    (∀ x x' y, t.eval L F x y = t.eval L F x' y) := by
  induction t with
  | var0 => exact Or.inl (fun _ _ _ => rfl)
  | var1 => exact Or.inr (fun _ _ _ => rfl)
  | lift t ih =>
      cases ih with
      | inl h => exact Or.inl (fun x y y' => congrArg L (h x y y'))
      | inr h => exact Or.inr (fun x x' y => congrArg L (h x x' y))
  | forget t ih =>
      cases ih with
      | inl h => exact Or.inl (fun x y y' => congrArg F (h x y y'))
      | inr h => exact Or.inr (fun x x' y => congrArg F (h x x' y))

/-- Hence no unary term is an injective pairing on a carrier with two
distinct points. The two-point hypothesis is essential: on a subsingleton
pairing is vacuous. -/
theorem uterm_no_injective_pair {X Y : Type} (L F : X → X) (t : UTerm)
    (pair : X → Y) (a b : X) (hab : a ≠ b)
    (hinj : ∀ x y x' y', pair (t.eval L F x y) = pair (t.eval L F x' y') →
      x = x' ∧ y = y') : False := by
  cases uterm_depends_one L F t with
  | inl h =>
      have := (hinj a a a b (congrArg pair (h a a b))).2
      exact hab this
  | inr h =>
      have := (hinj a a b a (congrArg pair (h a b a))).1
      exact hab this

/-- Retraction without commutation (the audited example shape), and the
exact extra hypotheses that DO force commutation: image preservation.
`down ∘ up = id` makes `down` injective on the image of `up`; so if
`targetOp (up a)` stays in the image and recovered dynamics holds,
commutation follows. Without image preservation it can fail off-image. -/
theorem commutation_of_image_preserving {X Y : Type}
    {up : X → Y} {down : Y → X} {sourceOp : X → X} {targetOp : Y → Y}
    (retract : ∀ x, down (up x) = x)
    (recovered : ∀ a, down (targetOp (up a)) = sourceOp a)
    (image : ∀ a, ∃ b, targetOp (up a) = up b) :
    ∀ a, targetOp (up a) = up (sourceOp a) := by
  intro a
  obtain ⟨b, hb⟩ := image a
  have hb2 : b = sourceOp a := by
    have h := recovered a
    rw [hb, retract] at h
    exact h
  rw [hb, hb2]

/-- Surjectivity of `up` is a sufficient special case (then image
preservation is automatic). -/
theorem commutation_of_surjective {X Y : Type}
    {up : X → Y} {down : Y → X} {sourceOp : X → X} {targetOp : Y → Y}
    (retract : ∀ x, down (up x) = x)
    (recovered : ∀ a, down (targetOp (up a)) = sourceOp a)
    (surj : ∀ y, ∃ x, up x = y) :
    ∀ a, targetOp (up a) = up (sourceOp a) :=
  commutation_of_image_preserving retract recovered
    (fun a => (surj (targetOp (up a))).elim fun x hx => ⟨x, hx.symm⟩)

/-- The failure is exactly off-image: retraction + recovered dynamics,
no commutation. -/
theorem retraction_without_commutation :
    ∃ (up : Bool → Bool × Bool) (down : Bool × Bool → Bool)
      (sourceOp : Bool → Bool) (targetOp : Bool × Bool → Bool × Bool),
      (∀ x, down (up x) = x) ∧
      (∀ a, down (targetOp (up a)) = sourceOp a) ∧
      ¬ (∀ a, targetOp (up a) = up (sourceOp a)) := by
  refine ⟨fun x => (x, false), Prod.fst, fun _ => false,
    fun p => (false, p.1), fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  exact Bool.noConfusion (congrArg Prod.snd (h true))

/-- PreMark: NO reader on Empty at all — naturality is not needed for
the impossibility. The audited statement is weaker than what its proof
gives. Conversely naturality is exactly what forces a slot choice. -/
abbrev Read (S : Type) := (X : Type) → (S → X) → X

theorem no_reader_empty_at_all (r : Read Empty) : False :=
  nomatch (r Empty id)

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

theorem natural_reader_iff_nonempty (S : Type) :
    (∃ r : Read S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _⟩; exact ⟨r S id⟩
  · rintro ⟨s⟩
    exact ⟨fun _ a => a s, fun _ _ _ _ => rfl⟩

/-- Apartness laws are independent in finite models:
(1) irrefl + symm does not imply cotrans (symmetrized single edge on
three points, bystander 2);
(2) irrefl + cotrans does not imply symm (oriented edge on Bool);
(3) irrefl + symm + cotrans does not imply tightness
(first-coordinate apartness on Bool × Bool).
Orientation is data lost by symmetrization. -/
def Cotrans {X : Type} (r : X → X → Prop) : Prop :=
  ∀ x y, r x y → ∀ z, r x z ∨ r z y

inductive Tri where | t0 | t1 | t2
deriving DecidableEq

def edgeSym : Tri → Tri → Prop
  | .t0, .t1 => True
  | .t1, .t0 => True
  | _, _ => False

theorem edgeSym_irrefl_symm_not_cotrans :
    (∀ x, ¬ edgeSym x x) ∧
    (∀ x y, edgeSym x y → edgeSym y x) ∧
    ¬ Cotrans edgeSym := by
  refine ⟨fun x => by cases x <;> simp [edgeSym],
    fun x y h => by cases x <;> cases y <;> simp_all [edgeSym], ?_⟩
  intro h
  cases h Tri.t0 Tri.t1 trivial Tri.t2 with
  | inl h1 => exact h1
  | inr h2 => exact h2

def edgeDir : Bool → Bool → Prop
  | false, true => True
  | _, _ => False

theorem edgeDir_irrefl_cotrans_not_symm :
    (∀ x, ¬ edgeDir x x) ∧ Cotrans edgeDir ∧
    ¬ (∀ x y, edgeDir x y → edgeDir y x) := by
  refine ⟨fun x => by cases x <;> simp [edgeDir], ?_, ?_⟩
  · intro x y h z
    cases x <;> cases y <;> cases z <;> simp_all [edgeDir]
  · intro h
    exact h false true trivial

def apartFst (x y : Bool × Bool) : Prop := x.1 ≠ y.1

theorem apartFst_cotrans_not_tight :
    (∀ x, ¬ apartFst x x) ∧
    (∀ x y, apartFst x y → apartFst y x) ∧
    Cotrans apartFst ∧
    ¬ (∀ x y, ¬ apartFst x y → x = y) := by
  refine ⟨fun x h => h rfl, fun _ _ h => Ne.symm h, ?_, ?_⟩
  · intro x y h z
    by_cases e : x.1 = z.1
    · exact Or.inr (fun f => h (e.trans f))
    · exact Or.inl e
  · intro tight
    have e := tight (false, false) (false, true) (fun h => h rfl)
    exact Bool.noConfusion (congrArg Prod.snd e)

/-- Symmetrization loses orientation: the two oriented edges differ,
their symmetrizations agree. -/
theorem orientation_lost_by_symmetrization :
    (fun x y : Bool => edgeDir x y ∨ edgeDir y x) =
      (fun x y : Bool => edgeDir y x ∨ edgeDir x y) ∧
    edgeDir false true ∧ ¬ edgeDir true false := by
  refine ⟨funext fun x => funext fun y => by
    cases x <;> cases y <;> simp [edgeDir, Or.comm], trivial, fun h => h⟩

/-! ## H. Fugu adversarial: maximal vs greatest, minimality, termination -/

/-- Two maximal congruences separating 0 from 1 (identity operation, so
congruence = equivalence), incomparable, with NO greatest separating
congruence: any equivalence containing both merges 0 and 1 via 2.
This refutes "the coarsest refinement separating d" as a greatest
element; only maximal elements exist, and they are not unique.
Contrast: the greatest stable refinement contained in a fixed kernel
exists because that family is meet/intersection closed; the separating
family is not join closed. -/
def sepA (x y : Tri) : Prop := (x = Tri.t1 ↔ y = Tri.t1)
def sepB (x y : Tri) : Prop := (x = Tri.t0 ↔ y = Tri.t0)

theorem sepA_equiv : Equivalence sepA :=
  ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

theorem sepB_equiv : Equivalence sepB :=
  ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

theorem sep_both_separate :
    ¬ sepA Tri.t0 Tri.t1 ∧ ¬ sepB Tri.t0 Tri.t1 := by
  simp [sepA, sepB]

theorem sep_incomparable :
    ¬ (∀ x y, sepA x y → sepB x y) ∧ ¬ (∀ x y, sepB x y → sepA x y) := by
  constructor
  · intro h
    have h1 : sepA Tri.t0 Tri.t2 := by simp [sepA]
    have h2 : ¬ sepB Tri.t0 Tri.t2 := by simp [sepB]
    exact h2 (h Tri.t0 Tri.t2 h1)
  · intro h
    have h1 : sepB Tri.t1 Tri.t2 := by simp [sepB]
    have h2 : ¬ sepA Tri.t1 Tri.t2 := by simp [sepA]
    exact h2 (h Tri.t1 Tri.t2 h1)

theorem sep_no_greatest :
    ¬ ∃ S : Tri → Tri → Prop, Equivalence S ∧
      (∀ x y, sepA x y → S x y) ∧ (∀ x y, sepB x y → S x y) ∧
      ¬ S Tri.t0 Tri.t1 := by
  rintro ⟨S, heq, hA, hB, hsep⟩
  apply hsep
  exact heq.trans (hA Tri.t0 Tri.t2 (by simp [sepA]))
    (hB Tri.t2 Tri.t1 (by simp [sepB]))

/-- Each is maximal among separating equivalences: any separating
equivalence containing sepA equals sepA (pointwise). So maximality
holds, greatestness and uniqueness fail. -/
theorem sepA_maximal {S : Tri → Tri → Prop} (heq : Equivalence S)
    (hsub : ∀ x y, sepA x y → S x y) (hsep : ¬ S Tri.t0 Tri.t1) :
    ∀ x y, S x y → sepA x y := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [sepA] <;>
    solve
      | exact hsep hxy
      | exact hsep (heq.symm hxy)
      | exact hsep (heq.trans hxy (hsub Tri.t2 Tri.t0 (by simp)))
      | exact hsep (heq.symm (heq.trans hxy (hsub Tri.t2 Tri.t0 (by simp))))
      | exact hsep (heq.trans (hsub Tri.t0 Tri.t2 (by simp)) hxy)
      | exact hsep (heq.symm (heq.trans (hsub Tri.t2 Tri.t0 (by simp)) hxy))

/-- Fugu Prompt 2 minimality is false: THREE elements suffice for
naive repair destroying a quotient operation. E = universal (a
congruence for any f), demand {t0,t1}, naive split {t0}|{t1,t2},
f t1 = t0, f t2 = t2: t1 ~ t2 naively but f t1 ≁ f t2. -/
def f3 : Tri → Tri
  | .t0 => .t0
  | .t1 => .t0
  | .t2 => .t2

def naive3 (x y : Tri) : Prop := (x = Tri.t0 ↔ y = Tri.t0)

theorem naive_repair_three_elements :
    Equivalence naive3 ∧ ¬ naive3 Tri.t0 Tri.t1 ∧
    naive3 Tri.t1 Tri.t2 ∧ ¬ naive3 (f3 Tri.t1) (f3 Tri.t2) := by
  refine ⟨⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
    by simp [naive3], by simp [naive3], by simp [naive3, f3]⟩

/-- Nontermination without a measure: the two-state flip rewrite has
no irreducible state; termination/confluence/normal-form claims need
the decreasing-cost hypothesis, which is a Term, not a default. -/
theorem flip_rewrite_no_normal_form :
    ∀ b : Bool, (!b) ≠ b := by decide

/-! ## Physics boundaries: Bell / PR / Tsirelson / flat path -/

def sgn (b : Bool) : Int := if b then -1 else 1

/-- Deterministic local assignments obey CHSH ≤ 2 (exact integers).
This is the finite core of Bell: a positive joint law over counterfactual
assignments (a0,a1,b0,b1) inherits the bound by convexity. It assumes
that joint law; it does not rule out probe-history dependence,
superdeterminism, retrocausal or signed-weight models. -/
theorem chsh_deterministic_bound (a0 a1 b0 b1 : Bool) :
    sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0
      - sgn a1 * sgn b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- PR-box correlators reach CHSH = 4: no-signalling contextual tables
alone do not imply the Tsirelson bound 2√2, Hilbert space, or complex
amplitudes. Extra composition/symmetry postulates are Terms. -/
def prCorr (x y : Bool) : Int := if x && y then -1 else 1

theorem pr_chsh_four :
    prCorr false false + prCorr false true + prCorr true false
      - prCorr true true = 4 := by decide

/-- PR distribution is no-signalling: Alice's marginal is 1/2
independent of Bob's setting (exact rationals). -/
def prProb (a b x y : Bool) : Rat :=
  if (a != b) = (x && y) then 1 / 2 else 0

theorem pr_no_signalling (a x y : Bool) :
    prProb a false x y + prProb a true x y = 1 / 2 := by
  cases a <;> cases x <;> cases y <;> decide +kernel

/-- Flat path discrepancy: 3-4-5 interval steps in flat 1+1 Minkowski
give proper-time gap 10 - 6 = 4 with no curvature predicate anywhere.
Nonzero discrepancy does not imply curvature; equally, this finite
witness does not derive flatness of any physical spacetime. -/
theorem flat_twin_discrepancy :
    (3 : Int) * 3 + 4 * 4 = 5 * 5 ∧ (10 : Int) - 6 = 4 ∧
    (10 : Int) ≠ 6 := by decide

end AuditC

#print axioms AuditC.ragged_add_truncates
#print axioms AuditC.oob_steps_are_identity
#print axioms AuditC.scale_by_zero_would_collapse
#print axioms AuditC.shape_admits_ragged
#print axioms AuditC.shape_not_unique_rowcount
#print axioms AuditC.shape_not_unique_same_dims
#print axioms AuditC.rowEquivalent_length
#print axioms AuditC.inU_width_leak
#print axioms AuditC.inU_no_complement
#print axioms AuditC.min_mul_min_all
#print axioms AuditC.clip_sub_fails
#print axioms AuditC.uterm_depends_one
#print axioms AuditC.uterm_no_injective_pair
#print axioms AuditC.commutation_of_image_preserving
#print axioms AuditC.retraction_without_commutation
#print axioms AuditC.no_reader_empty_at_all
#print axioms AuditC.natural_reader_iff_nonempty
#print axioms AuditC.edgeSym_irrefl_symm_not_cotrans
#print axioms AuditC.edgeDir_irrefl_cotrans_not_symm
#print axioms AuditC.apartFst_cotrans_not_tight
#print axioms AuditC.orientation_lost_by_symmetrization
#print axioms AuditC.sep_no_greatest
#print axioms AuditC.sepA_maximal
#print axioms AuditC.naive_repair_three_elements
#print axioms AuditC.chsh_deterministic_bound
#print axioms AuditC.pr_chsh_four
#print axioms AuditC.pr_no_signalling
#print axioms AuditC.flat_twin_discrepancy
