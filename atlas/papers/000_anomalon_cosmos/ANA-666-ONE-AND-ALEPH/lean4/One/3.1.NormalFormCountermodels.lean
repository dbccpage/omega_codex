import One.«1.0.Core»
import One.«1.1.Aleph»
import One.«3.0.RepairBoundaries»

/-!
# ANA-666 differential audit, Slice B completion: normal-form countermodels

AuthorityEffect: None. GenesisEffect: None. No push.

Drop-in completion of the PR #1509 staged
`NormalFormCountermodels.lean` (`lean4/One/DifferentialAudit/`).
Parallel owners eliminated or transported:

* Row equivalence closure: owner `Aleph.Chains.Path`; `RowEquivalent`
  is the symmetric closure stated as a `Path` over
  `RowStep M N ∨ RowStep N M`, with the staged constructors recovered
  as theorems. No parallel closure inductive.
* Lift/forget terms: owner `One.Dual.Words.Term`/`value`/`unary`/
  `noPair`. The staged parallel `UTerm` grammar is deleted;
  depends-on-one-input is transported from the owner's `unary`.
* Apartness laws: `One.Kernel.Irrefl`/`One.Kernel.Symm` owners;
  `Cotrans` is the third field of fm/lean `Aleph.Apartness.IsApart`
  (fetched 2026-12-17; different Lake project, statement-level
  transport only). Tightness is not a field of `IsApart`.
* Saturation: owner `Aleph.Algebra.cap`/`capAdd`/`capMul`
  (`cap r a = min (r+1) a`); the staged `min t` laws are transported
  to the owner and back.
* Maximal vs greatest: ordering convention declared in §H
  (coarser = larger). `Aleph.Dynamics.largest` is the greatest
  stable refinement inside a fixed kernel — a different family,
  meet-closed; the separating family here is not join-closed.
  `no_largest`/`repair_breaks_step` are the sibling module's.
  Correction of the existing claim, no new name: `sepA`/`sepB` are
  maximal separating *equivalences*, not congruences — `sepB` is not
  a congruence for `f3` and not stable under it (§H2). Observational
  separation, algebraic congruence/stability, conditional uniqueness
  and existence are four separate obligations (§H2); certificate,
  algorithm and checker are three more (§D1b): a certificate for one
  input is not an algorithm, certificates for all inputs give an
  algorithm only by uniform selection (`Classical.choice`), and
  checker rejection is not non-existence of a certificate.
* RREF: six separations among well-formedness, certificate,
  row-equivalence, uniqueness, algorithm, verification (§D1b), with
  the canonical contract stated once (`RREFContract`) and the
  certificate transported to it. Uniqueness of the RREF result under
  the full contract is NOT refuted and NOT proved here; what is
  separated is exactly what each component does not give.

Definitions in §D are copied (renamed namespace only) from the N1
module in `gemini.md` lines 110–191 (RREF) and 336–590 (Boolean
union, Nat semiring saturation), so the countermodels apply to the
audited definitions themselves, not to paraphrases.

Lean 4.33.0 core only. No Mathlib, no sorry/admit/new axioms, no
floats. Exact Rat/Int/Nat only.
-/
set_option autoImplicit false

namespace One.DifferentialAudit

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

/-- Row equivalence is the symmetric closure of `RowStep`, stated
with the owner's generic closure `Aleph.Chains.Path`. The staged
inductive's constructors are recovered as theorems below; there is
no parallel closure owner. -/
abbrev RowEquivalent : Mat → Mat → Prop :=
  Aleph.Chains.Path (fun M N => RowStep M N ∨ RowStep N M)

theorem rowEquivalent_refl (M : Mat) : RowEquivalent M M :=
  Aleph.Chains.Path.stay M

theorem rowEquivalent_step {M N : Mat} (h : RowStep M N) :
    RowEquivalent M N :=
  Aleph.Chains.Path.step (Aleph.Chains.Path.stay M) (Or.inl h)

theorem rowEquivalent_symm {M N : Mat} (h : RowEquivalent M N) :
    RowEquivalent N M :=
  Aleph.Chains.least _ (fun M N => RowEquivalent N M)
    rowEquivalent_refl
    (fun _ _ _ h₁ h₂ => Aleph.Chains.trans h₂ h₁)
    (fun _ _ hstep => Aleph.Chains.Path.step
      (Aleph.Chains.Path.stay _) (hstep.symm)) h

theorem rowEquivalent_trans {M N K : Mat} (h₁ : RowEquivalent M N)
    (h₂ : RowEquivalent N K) : RowEquivalent M K :=
  Aleph.Chains.trans h₁ h₂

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
  · exact rowEquivalent_step (h ▸ RowStep.add _ 0 1 1 (by decide))
  · exact rowEquivalent_symm
      (rowEquivalent_step (h ▸ RowStep.add _ 0 1 1 (by decide)))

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
  | stay => rfl
  | step _ hstep ih =>
      cases hstep with
      | inl hstep => exact (rowStep_length hstep).trans ih
      | inr hstep => exact (rowStep_length hstep).symm.trans ih

/-! ## D1b. RREF: six separations and the canonical contract

Well-formedness, certificate, row-equivalence, uniqueness, algorithm
and verification are six different statements. The canonical contract
is stated once; each separation below is a theorem, not a remark.
Uniqueness of the result under the full contract is neither proved
nor refuted here: it needs a row-space invariant that the audited
certificate does not contain, and claiming either direction without
that invariant would be the error this section exists to fence. -/

def WellFormed (M : Mat) (width : Nat) : Prop :=
  ∀ row, row ∈ M → row.length = width

/-- The canonical RREF contract: well-formed source and result at one
width, row-equivalent, result in RREF shape. -/
def RREFContract (source : Mat) (width : Nat) (result : Mat) : Prop :=
  WellFormed source width ∧ WellFormed result width ∧
  RowEquivalent source result ∧ RREFShape result

/-- Certificate = contract, transported: `RREFCert` is exactly the
contract with the result packaged. Nothing more is in the
certificate: no uniqueness field, no algorithm, no checker. -/
theorem cert_iff_contract (source : Mat) (width : Nat) :
    Nonempty (RREFCert source width) ↔
      ∃ result, RREFContract source width result := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.result, c.sourceWidth, c.resultWidth, c.derivation, c.shape⟩
  · rintro ⟨result, hsrc, hres, hderiv, hshape⟩
    exact ⟨⟨result, hderiv, hshape, hsrc, hres⟩⟩

/-- Separation 1: well-formed does not imply shape. -/
theorem rref_sep_wellformed_not_shape :
    WellFormed [[2]] 1 ∧ ¬ RREFShape [[2]] := by
  refine ⟨fun row hrow => by simp at hrow; subst hrow; rfl, ?_⟩
  intro hshape
  have h := hshape.2.1 [2] List.mem_cons_self 0 rfl
  simp at h

/-- Separation 2: shape does not imply well-formed at any width. -/
theorem rref_sep_shape_not_wellformed :
    RREFShape [[1, 1], []] ∧ ∀ width, ¬ WellFormed [[1, 1], []] width := by
  refine ⟨shape_admits_ragged, fun width hWF => ?_⟩
  have h1 := hWF [1, 1] List.mem_cons_self
  have h2 := hWF [] (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

/-- Separation 3a: row-equivalence does not preserve well-formedness
(the truncation step), in either direction, because the symmetric
closure is by fiat. Row count is preserved (`rowEquivalent_length`);
width is not. -/
theorem rref_sep_rowEquiv_not_wellformed :
    RowEquivalent [[1, 2], [1]] [[2], [1]] ∧
    (∀ width, ¬ WellFormed [[1, 2], [1]] width) ∧
    WellFormed [[2], [1]] 1 ∧ ¬ RREFShape [[2], [1]] := by
  refine ⟨ragged_add_truncates.2.1, fun width hWF => ?_,
    fun row hrow => by simp at hrow; rcases hrow with rfl | rfl <;> rfl, ?_⟩
  · have h1 := hWF [1, 2] List.mem_cons_self
    have h2 := hWF [1] (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.length_cons, List.length_nil] at h1 h2; omega
  · intro hshape
    have hord := hshape.1
    simp only [List.map_cons, List.map_nil] at hord
    have hlt := hord.1 0 List.mem_cons_self
    omega

/-- Separation 3b: row-equivalence does not preserve shape. -/
theorem rref_sep_rowEquiv_not_shape :
    RREFShape [[1]] ∧ ¬ RREFShape [[2]] ∧
    RowEquivalent [[1]] [[2]] := by
  refine ⟨?_, rref_sep_wellformed_not_shape.2, ?_⟩
  · simp [RREFShape, OrderedPivots, rowPivot?, pivotFrom]
    intro row other p hr ho hp _
    cases hr <;> cases ho <;> simp_all [pivotFrom]
  · have h : scaleRow [[1]] 0 2 = [[2]] := by decide +kernel
    exact rowEquivalent_step (h ▸ RowStep.scale _ 0 2 (by decide +kernel))

/-- Separation 4: shape + well-formedness + same dimensions does not
give uniqueness. The row-equivalence link to a fixed source is the
missing ingredient, and even with it uniqueness is the unproved
row-space theorem, not a field of the certificate. -/
theorem rref_sep_uniqueness :
    RREFShape [[1, 0]] ∧ RREFShape [[0, 1]] ∧
    WellFormed [[1, 0]] 2 ∧ WellFormed [[0, 1]] 2 ∧
    ([[1, 0]] : Mat) ≠ [[0, 1]] := by
  obtain ⟨h1, h2, hne⟩ := shape_not_unique_same_dims
  refine ⟨h1, h2, fun row hrow => by simp at hrow; subst hrow; rfl,
    fun row hrow => by simp at hrow; subst hrow; rfl, hne⟩

/-- Derivations are not canonical data: a derivation may contain
arbitrarily many out-of-range junk steps, and the derivation field
is a proof, so two certificates with the same result are equal by
proof irrelevance. A certificate therefore determines neither a
derivation nor a computation. -/
theorem rref_derivation_not_canonical :
    RowStep [[1]] [[1]] ∧
    (∀ c₁ c₂ : RREFCert [[1]] 1, c₁.result = c₂.result → c₁ = c₂) := by
  constructor
  · have h := (oob_steps_are_identity [[1]] 0).1
    exact h ▸ RowStep.swap _ 6 10
  · intro c₁ c₂ hres
    cases c₁; cases c₂
    simp only [] at hres
    subst hres
    rfl

/-- An algorithm is a total function with a correctness contract.
The identity algorithm terminates trivially and is not correct:
termination is not correctness. -/
def AlgorithmCorrect (f : Mat → Mat) (width : Nat) : Prop :=
  ∀ M, WellFormed M width → RREFContract M width (f M)

theorem rref_naive_algorithm_not_correct :
    ¬ AlgorithmCorrect (fun M => M) 1 := by
  intro h
  have hcon := h [[2]] rref_sep_wellformed_not_shape.1
  exact rref_sep_wellformed_not_shape.2 hcon.2.2.2

/-- Separation 5a: algorithm → certificate is constructive. -/
theorem rref_algorithm_to_cert {f : Mat → Mat} {width : Nat}
    (hf : AlgorithmCorrect f width) (M : Mat) (hM : WellFormed M width) :
    Nonempty (RREFCert M width) :=
  (cert_iff_contract M width).mpr ⟨f M, hf M hM⟩

/-- Separation 5b: certificates for all inputs → algorithm needs
choice: the certificate's result is data, but selecting it uniformly
from a `∀ M, Nonempty (RREFCert M width)` hypothesis is a uniform
selection principle, supplied here by `Classical.choice`. Axiom
fence: both directions inherit `Classical.choice` transitively from
the audited `RowStep` substrate (List indexing in
`swapRows`/`scaleRow`/`addScaleRow`), so the separation is at
statement level — a function with a contract vs a ∀∃ existence
claim — not an axiom delta between the two theorems. -/
theorem rref_certs_to_algorithm {width : Nat}
    (h : ∀ M, WellFormed M width → Nonempty (RREFCert M width)) :
    ∃ f, AlgorithmCorrect f width := by
  classical
  refine ⟨fun M => if hM : WellFormed M width then
    (Classical.choice (h M hM)).result else M, fun M hM => ?_⟩
  show RREFContract M width
    (if hM' : WellFormed M width then
      (Classical.choice (h M hM')).result else M)
  rw [dif_pos hM]
  exact ⟨hM, (Classical.choice (h M hM)).resultWidth,
    (Classical.choice (h M hM)).derivation,
    (Classical.choice (h M hM)).shape⟩

/-- Verification: a Bool checker for well-formedness + shape. -/
def orderedPivotsBool : List (Option Nat) → Bool
  | [] => true
  | none :: os => os.all (fun o => o == none)
  | some p :: os =>
      os.all (fun o => match o with | none => true | some q => p < q) &&
      orderedPivotsBool os

def shapeBool (M : Mat) : Bool :=
  orderedPivotsBool (M.map rowPivot?) &&
  M.all (fun row => match rowPivot? row with
    | none => true
    | some p => decide (row[p]? = some 1)) &&
  M.all (fun row => M.all (fun other => match rowPivot? row with
    | none => true
    | some p => decide (other = row) ||
        decide ((other[p]?).getD 0 = 0)))

def verifyRREF (M : Mat) (width : Nat) : Bool :=
  M.all (fun row => row.length == width) && shapeBool M

theorem orderedPivotsBool_sound :
    ∀ os : List (Option Nat), orderedPivotsBool os = true →
      OrderedPivots os
  | [], _ => trivial
  | none :: os, h => by
      intro o ho
      have hall : os.all (fun o => o == none) = true := h
      have := List.all_eq_true.mp hall o ho
      cases o with
      | none => rfl
      | some q => simp at this
  | some p :: os, h => by
      have h' : (os.all (fun o => match o with
            | none => true | some q => p < q) &&
          orderedPivotsBool os) = true := h
      rw [Bool.and_eq_true] at h'
      refine ⟨fun q hq => ?_, orderedPivotsBool_sound os h'.2⟩
      have := List.all_eq_true.mp h'.1 (some q) hq
      exact of_decide_eq_true this

/-- The checker is sound for the contract components it checks:
well-formedness and shape. It does not check row-equivalence to any
source, and acceptance does not give uniqueness (next theorem). -/
theorem verifyRREF_sound {M : Mat} {width : Nat}
    (h : verifyRREF M width = true) :
    WellFormed M width ∧ RREFShape M := by
  unfold verifyRREF shapeBool at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hWF, ⟨hord, hpiv⟩, hclean⟩ := h
  refine ⟨fun row hrow => by
    have := List.all_eq_true.mp hWF row hrow
    exact of_decide_eq_true (by simpa using this), ?_, ?_, ?_⟩
  · exact orderedPivotsBool_sound _ hord
  · intro row hrow p hp
    have := List.all_eq_true.mp hpiv row hrow
    rw [hp] at this
    exact of_decide_eq_true this
  · intro row other p hrow hother hp hne
    have h1 := List.all_eq_true.mp hclean row hrow
    have h2 := List.all_eq_true.mp h1 other hother
    rw [hp] at h2
    rw [Bool.or_eq_true] at h2
    cases h2 with
    | inl he => exact absurd (of_decide_eq_true he) hne
    | inr he => exact of_decide_eq_true he

/-- Separation 6: verification accepts two different results at the
same width (no uniqueness), rejects a matrix row-equivalent to an
accepted one (verification ≠ row-equivalence), and the shape-only
checker accepts the ragged matrix that the width checker rejects
(shape verification ≠ well-formedness verification). -/
theorem rref_sep_verification :
    verifyRREF [[1, 0]] 2 = true ∧ verifyRREF [[0, 1]] 2 = true ∧
    verifyRREF [[2]] 1 = false ∧ RowEquivalent [[1]] [[2]] ∧
    shapeBool [[1, 1], []] = true ∧
    verifyRREF [[1, 1], []] 2 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    rref_sep_rowEquiv_not_shape.2.2, by decide +kernel,
    by decide +kernel⟩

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

/-- Canonical contract for the union closure, repaired: if every
generator has length `width`, every member does. The leak above is
exactly the missing generator hypothesis; with it, closure stays
inside the width-`width` Boolean vectors. -/
theorem inU_length_of_generators {width : Nat} {A : List (List Bool)}
    {u : List Bool} (hA : ∀ v ∈ A, v.length = width)
    (h : InU width A u) : u.length = width := by
  obtain ⟨e, rfl⟩ := h
  induction e with
  | empty => simp [evalU]
  | gen v hv => exact hA v hv
  | union e f ihe ihf =>
      simp [evalU, List.length_zipWith, ihe, ihf]

theorem union_closure_contract :
    InU 2 [[true]] [true] ∧
    (∀ u, InU 2 [[true, false]] u → u.length = 2) ∧
    ¬ InU 1 [[false]] [true] :=
  ⟨inU_width_leak.1,
   fun u h => inU_length_of_generators
     (fun v hv => by simp at hv; subst hv; rfl) h,
   inU_no_complement⟩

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

/-- Saturation transport to the owner: `Aleph.Algebra.cap r a` is
`min (r+1) a`, so the `min t` semiring laws above are the owner's
`capAdd`/`capMul` at `t = r+1`, and conversely every `min t` law
with `0 < t` is a cap law at `r = t-1`. The audited saturation is
not a parallel owner. -/
theorem cap_eq_min_succ (r a : Nat) :
    Aleph.Algebra.cap r a = min (r + 1) a := rfl

theorem min_succ_add_owner (r x y : Nat) :
    min (r + 1) (min (r + 1) x + min (r + 1) y) =
      min (r + 1) (x + y) :=
  Aleph.Algebra.capAdd r x y

theorem min_succ_mul_owner (r x y : Nat) :
    min (r + 1) (min (r + 1) x * min (r + 1) y) =
      min (r + 1) (x * y) :=
  Aleph.Algebra.capMul r x y

/-- Clipping is not injective at the top and carries no overflow
flag: distinct overflowing values have the same saturated value.
This is the same boundary as `no_negcert_at_top`. -/
theorem clip_not_injective_at_top (t : Nat) :
    min t (t + 1) = min t (t + 2) ∧ t + 1 ≠ t + 2 := by
  constructor
  · simp [Nat.min_eq_left (Nat.le_succ t),
      Nat.min_eq_left (by omega : t ≤ t + 2)]
  · omega

/-! ## E. Below Mark: forced vs sufficient vs primitive vs host -/

/-- Lift/forget terms are the owner's `One.Dual.Words.Term`/`value`;
the staged parallel `UTerm` grammar is deleted. Distinction: the
owner grammar also has `lit`, so a term may depend on neither input;
depends-on-at-most-one and no-pairing are unchanged. This is a
statement about THIS signature (unary lift/forget only, no binary
constructor/diagonal); it does not by itself establish independence
of any four proposed sub-Mark mechanisms. -/
theorem term_depends_one {X : Type} (L F : X → X)
    (t : One.Dual.Words.Term X) :
    (∀ x y y', One.Dual.Words.value L F x y t =
      One.Dual.Words.value L F x y' t) ∨
    (∀ x x' y, One.Dual.Words.value L F x y t =
      One.Dual.Words.value L F x' y t) := by
  cases One.Dual.Words.unary L F t with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (fun x x' y => h y x x')

/-- Hence no lift/forget term is an injective pairing on a carrier
with two distinct points: the owner's `noPair`, transported. The
two-point hypothesis is essential: on a subsingleton pairing is
vacuous. -/
theorem term_no_injective_pair {X Y : Type} (L F : X → X)
    (t : One.Dual.Words.Term X) (pair : X → Y) (a b : X) (hab : a ≠ b)
    (hinj : ∀ x y x' y',
      pair (One.Dual.Words.value L F x y t) =
        pair (One.Dual.Words.value L F x' y' t) →
      x = x' ∧ y = y') : False :=
  One.Dual.Words.noPair L F t a b hab
    (fun x y u v h => hinj x y u v (congrArg pair h))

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

/-- Owner transport: a natural reader exists on the owner's Mark
(`One.Fence.Mark = Unit`) and none, natural or not, on the empty
carrier. `One.Kernel.mark_no_witnessed` is the distinction-side
statement of the same boundary. -/
theorem reader_mark_empty :
    (∃ r : Read One.Fence.Mark, Natural r) ∧
    ¬ Nonempty (Read Empty) ∧
    ¬ Nonempty (One.Kernel.Witnessed One.Fence.Mark) :=
  ⟨(natural_reader_iff_nonempty One.Fence.Mark).mpr ⟨One.Fence.token⟩,
   fun ⟨r⟩ => no_reader_empty_at_all r,
   One.Kernel.mark_no_witnessed⟩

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
    One.Kernel.Irrefl edgeSym ∧
    One.Kernel.Symm edgeSym ∧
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
    One.Kernel.Irrefl edgeDir ∧ Cotrans edgeDir ∧
    ¬ One.Kernel.Symm edgeDir := by
  refine ⟨fun x => by cases x <;> simp [edgeDir], ?_, ?_⟩
  · intro x y h z
    cases x <;> cases y <;> cases z <;> simp_all [edgeDir]
  · intro h
    exact h false true trivial

def apartFst (x y : Bool × Bool) : Prop := x.1 ≠ y.1

theorem apartFst_cotrans_not_tight :
    One.Kernel.Irrefl apartFst ∧
    One.Kernel.Symm apartFst ∧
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

/-- Two maximal separating equivalences for `t0`/`t1`, incomparable,
with NO greatest separating equivalence: any equivalence containing
both merges `t0` and `t1` via `t2`. These are equivalences, not
congruences for `f3` below (`naive_maximal_not_congruence`,
`observational_maximal_not_algebraic`); calling them congruences
without an operation, or for `f3`, is false. This refutes "the
coarsest refinement separating d" as a greatest element; only maximal
elements exist, and they are not unique. Contrast: the greatest
stable refinement contained in a fixed kernel exists because that
family is meet/intersection closed; the separating family is not
join closed. -/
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

/-- Ordering convention, declared: admissible = equivalence
separating `t0` from `t1`; `SepLe S T` = `S` refines `T`
(pointwise inclusion), so coarser is larger and a greatest element
would be the coarsest separating equivalence. Under the opposite
convention the answer flips (below), so the convention is part of
the statement, not decoration. -/
def SepAdmissible (S : Tri → Tri → Prop) : Prop :=
  Equivalence S ∧ ¬ S Tri.t0 Tri.t1

def SepLe (S T : Tri → Tri → Prop) : Prop :=
  ∀ x y, S x y → T x y

def SepMaximal (S : Tri → Tri → Prop) : Prop :=
  SepAdmissible S ∧ ∀ T, SepAdmissible T → SepLe S T → SepLe T S

def SepGreatest (S : Tri → Tri → Prop) : Prop :=
  SepAdmissible S ∧ ∀ T, SepAdmissible T → SepLe T S

theorem sepA_admissible : SepAdmissible sepA :=
  ⟨sepA_equiv, sep_both_separate.1⟩

theorem sepB_admissible : SepAdmissible sepB :=
  ⟨sepB_equiv, sep_both_separate.2⟩

theorem sepB_maximal {S : Tri → Tri → Prop} (heq : Equivalence S)
    (hsub : ∀ x y, sepB x y → S x y) (hsep : ¬ S Tri.t0 Tri.t1) :
    ∀ x y, S x y → sepB x y := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [sepB] <;>
    solve
      | exact hsep hxy
      | exact hsep (heq.symm hxy)
      | exact hsep (heq.trans hxy (hsub Tri.t2 Tri.t1 (by simp)))
      | exact hsep (heq.trans (heq.symm hxy)
          (hsub Tri.t2 Tri.t1 (by simp)))

theorem sepA_isMaximal : SepMaximal sepA :=
  ⟨sepA_admissible, fun _T hT hle =>
    sepA_maximal hT.1 hle hT.2⟩

theorem sepB_isMaximal : SepMaximal sepB :=
  ⟨sepB_admissible, fun _T hT hle =>
    sepB_maximal hT.1 hle hT.2⟩

/-- Stronger than no-greatest: `sepA` and `sepB` have no common
upper bound in the admissible family at all. The family is not
join-closed; maximal elements exist, are incomparable, and are not
unique. -/
theorem sep_no_common_upper_bound :
    ¬ ∃ T, SepAdmissible T ∧ SepLe sepA T ∧ SepLe sepB T := by
  rintro ⟨T, hT, hA, hB⟩
  exact sep_no_greatest ⟨T, hT.1, hA, hB, hT.2⟩

theorem sep_no_greatest_element : ¬ ∃ S, SepGreatest S := by
  rintro ⟨S, hS⟩
  exact sep_no_common_upper_bound
    ⟨S, hS.1, hS.2 sepA sepA_admissible, hS.2 sepB sepB_admissible⟩

theorem sep_maximal_not_greatest :
    SepMaximal sepA ∧ SepMaximal sepB ∧
    ¬ (∀ x y, sepA x y ↔ sepB x y) ∧
    ¬ ∃ S, SepGreatest S :=
  ⟨sepA_isMaximal, sepB_isMaximal,
   fun h => sep_incomparable.1 (fun x y hxy => (h x y).mp hxy),
   sep_no_greatest_element⟩

/-- Convention check: under the opposite order (finer is larger),
equality is the greatest admissible element. "Maximal vs greatest"
has no convention-free answer; the separating family refutes the
coarsest-separating reading, which is the reading repair claims use. -/
theorem eq_greatest_opposite_order :
    SepAdmissible (fun x y : Tri => x = y) ∧
    ∀ T, SepAdmissible T →
      ∀ x y, x = y → T x y :=
  ⟨⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
    fun h => by cases h⟩,
   fun T hT x y hxy => hxy ▸ hT.1.refl x⟩

/-- Canonical-contract bundle: maximal separating equivalences with
no greatest (this section) alongside the owner's greatest stable
refinement inside a fixed kernel (`Aleph.Dynamics.largest`, whose
family is meet-closed). Both are true; they are different families
and neither substitutes for the other. Sibling-module form:
`no_largest`. -/
theorem maximal_vs_greatest_contract :
    SepMaximal sepA ∧ SepMaximal sepB ∧ (¬ ∃ S, SepGreatest S) ∧
    (∀ (step : Tri → Bool → Tri) (q : Tri → Bool)
      (R : Tri → Tri → Prop),
      (∀ x y, R x y → q x = q y) →
      (∀ x y, R x y → ∀ a, R (step x a) (step y a)) →
      ∀ x y, R x y → Aleph.Dynamics.Future step q x y) :=
  ⟨sepA_isMaximal, sepB_isMaximal, sep_no_greatest_element,
   fun step q R => Aleph.Dynamics.largest step q R⟩
-- The stability hypothesis in the owner's `largest` is load-bearing
-- and fails for the maximal separating equivalence `sepB` under `f3`
-- (`observational_maximal_not_algebraic`, §H2): maximality in the
-- separating family does not supply it.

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

/-- The naive-repair split is `sepB` itself: a maximal separating
equivalence that is not a congruence for `f3`. Maximality in the
separating family does not buy stability under the dynamics
(sibling-module form: `repair_breaks_step`). -/
theorem naive3_eq_sepB : naive3 = sepB := rfl

theorem naive_maximal_not_congruence :
    SepMaximal naive3 ∧
    ¬ ∀ x y, naive3 x y → naive3 (f3 x) (f3 y) := by
  refine ⟨naive3_eq_sepB ▸ sepB_isMaximal, fun h => ?_⟩
  exact naive_repair_three_elements.2.2.2
    (h Tri.t1 Tri.t2 naive_repair_three_elements.2.2.1)

/-- No measure decreases along the flip: termination by decreasing
measure is impossible, not merely unproved. The decreasing-cost
hypothesis is a Term that this rewrite does not carry. -/
theorem flip_no_measure :
    ¬ ∃ m : Bool → Nat, ∀ b, m (!b) < m b := by
  rintro ⟨m, hm⟩
  have h1 := hm false
  have h2 := hm true
  simp at h1 h2
  omega


/-! ## H2. Observational vs algebraic; conditional uniqueness vs existence

No new normal-form name is introduced here; the existing claims are
corrected and separated. A separating equivalence is an observational
object (which points a readout may still tell apart). A congruence for
an operation, and stability under a step in the owner's
`Aleph.Dynamics.largest`, are algebraic/dynamical conditions. Maximal
observational separation buys neither. Likewise conditional uniqueness
(uniqueness of a result *if* the stated hypotheses are supplied, as in
the GBQNF/DHNF routing/uniqueness theorems in their ANA-051 owner) is
not existence, and existence is not uniqueness. -/

/-- Observational maximality is not algebraicity: `sepB` is a maximal
separating equivalence (observational), is not a congruence for `f3`
(algebraic), and is not stable under the `f3` step, so the hypothesis
of the owner's `Aleph.Dynamics.largest` fails for it. The pair it
identifies, `t1 ~ t2`, is separated by one `f3` continuation, so it is
not future-equivalent either. -/
theorem observational_maximal_not_algebraic :
    SepMaximal sepB ∧
    ¬ (∀ x y, sepB x y → sepB (f3 x) (f3 y)) ∧
    ¬ Aleph.Dynamics.Future (fun (x : Tri) (_ : Unit) => f3 x)
        (fun x => decide (x = Tri.t0)) Tri.t1 Tri.t2 := by
  refine ⟨sepB_isMaximal, ?_, ?_⟩
  · intro hcong
    have h12 : sepB Tri.t1 Tri.t2 := by simp [sepB]
    have := hcong Tri.t1 Tri.t2 h12
    simp [sepB, f3] at this
  · intro hfut
    have h := hfut [()]
    simp [Aleph.Dynamics.run, f3] at h

/-- Conditional uniqueness is not existence, and existence is not
uniqueness. The flip rewrite has conditional uniqueness of normal
forms vacuously (any two would be equal) and no normal form at all.
RREF shape, conversely, has results in abundance with no uniqueness
from shape + well-formedness + dimensions alone. -/
theorem conditional_uniqueness_not_existence :
    (∀ a b : Bool, (!a) = a → (!b) = b → a = b) ∧
    (¬ ∃ a : Bool, (!a) = a) ∧
    (RREFShape [[1, 0]] ∧ RREFShape [[0, 1]] ∧
      WellFormed [[1, 0]] 2 ∧ WellFormed [[0, 1]] 2 ∧
      ([[1, 0]] : Mat) ≠ [[0, 1]]) := by
  refine ⟨fun a _ ha _ => by cases a <;> simp at ha,
    fun ⟨a, ha⟩ => by cases a <;> simp at ha,
    rref_sep_uniqueness⟩

/-- RREF uniqueness is exactly conditional: *if* the row-space
invariant (row-equivalent RREF-shaped matrices are equal) is supplied,
then any two certificates for one source have the same result, by
symmetry/transitivity of row-equivalence. The invariant is a
hypothesis here, not a field of `RREFCert` (`cert_iff_contract`
enumerates the fields) and not proved in this module; without it,
uniqueness is open here, neither proved nor refuted. -/
theorem rref_conditional_uniqueness {source : Mat} {width : Nat}
    (invariant : ∀ M N : Mat, RowEquivalent M N →
      RREFShape M → RREFShape N → M = N)
    (c₁ c₂ : RREFCert source width) :
    c₁.result = c₂.result :=
  invariant c₁.result c₂.result
    (rowEquivalent_trans (rowEquivalent_symm c₁.derivation)
      c₂.derivation)
    c₁.shape c₂.shape

/-- Checker rejection is not non-existence of a certificate, and one
certificate is not an algorithm: `verifyRREF [[2]] 1 = false`, yet
`[[2]]` has a certificate (scale by `1/2`), while the identity
algorithm is still not correct. Failure-to-find/rejection and
certified absence are different statements, as in the sibling
module's exhaustion separation. -/
theorem verify_rejection_not_no_cert :
    verifyRREF [[2]] 1 = false ∧
    Nonempty (RREFCert [[2]] 1) ∧
    ¬ AlgorithmCorrect (fun M => M) 1 := by
  refine ⟨rref_sep_verification.2.2.1, ?_,
    rref_naive_algorithm_not_correct⟩
  have hscale : scaleRow [[2]] 0 (1 / 2 : ExactQ) = [[1]] := by
    decide +kernel
  have hshape : RREFShape [[1]] :=
    rref_sep_rowEquiv_not_shape.1
  exact ⟨⟨[[1]],
    rowEquivalent_step (hscale ▸ RowStep.scale _ 0 (1 / 2)
      (by decide +kernel)),
    hshape,
    fun row hrow => by simp at hrow; subst hrow; rfl,
    fun row hrow => by simp at hrow; subst hrow; rfl⟩⟩

/-- The owner's word normal form, observational vs algebraic:
`One.Dual.Words.norm` exists for every word unconditionally, and
`allModels` says equality of normal forms is exactly agreement in
every lift/forget model (the algebraic/free reading). Agreement in
one model is weaker: `succ`/`pred` on `Nat` identifies `[down]` with
`[]` at `0`, although their normal forms differ. Uniqueness of the
normal form is conditional on the model class, not on one
observation. -/
theorem word_norm_observational_vs_algebraic :
    (∀ w : List One.Dual.Words.Op, ∃ p : One.Dual.Words.NF,
      p = One.Dual.Words.norm w) ∧
    (∀ u v : List One.Dual.Words.Op,
      One.Dual.Words.norm u = One.Dual.Words.norm v ↔
        ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) →
          ∀ x, One.Dual.Words.eval l f u x =
            One.Dual.Words.eval l f v x) ∧
    One.Dual.Words.eval Nat.succ Nat.pred [One.Dual.Words.Op.down] 0 =
      One.Dual.Words.eval Nat.succ Nat.pred [] 0 ∧
    One.Dual.Words.norm [One.Dual.Words.Op.down] ≠
      One.Dual.Words.norm [] :=
  ⟨fun w => ⟨One.Dual.Words.norm w, rfl⟩,
   fun u v => One.Dual.Words.allModels u v,
   rfl, by decide⟩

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

/-- Physics contract, bundled: deterministic assignments obey
CHSH ≤ 2, the PR correlators reach 4, and the PR distribution is
no-signalling. Hence no-signalling alone does not imply the CHSH
bound; the deterministic joint law is the priced assumption. -/
theorem chsh_contract :
    (∀ a0 a1 b0 b1 : Bool,
      sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0
        - sgn a1 * sgn b1 ≤ 2) ∧
    prCorr false false + prCorr false true + prCorr true false
      - prCorr true true = 4 ∧
    (∀ a x y : Bool, prProb a false x y + prProb a true x y = 1 / 2) ∧
    ¬ (4 : Int) ≤ 2 :=
  ⟨chsh_deterministic_bound, pr_chsh_four, pr_no_signalling, by decide⟩

/-! ## D1c. RREF uniqueness: row-space invariant proved; exact
remaining obligation; five obligations kept separate

Final repair (PR #1509). The five RREF obligations are distinct and
none inherits another's evidence:

1. **Soundness** of the checker: `verifyRREF_sound` (acceptance ⇒
   well-formed + shape; not row-equivalence, not uniqueness).
2. **Completeness** of the checker (`RREFCheckerComplete` below):
   NOT proved. No theorem here says every well-formed shape matrix
   is accepted by `verifyRREF`, and rejection is not non-existence
   of a certificate (`verify_rejection_not_no_cert`).
3. **Existence** of a certificate for every well-formed source
   (`RREFExistence` below): NOT proved. `cert_iff_contract` only
   repackages a supplied result; `rref_certs_to_algorithm` turns a
   ∀∃ existence hypothesis into an algorithm by choice, it does not
   supply the hypothesis.
4. **Uniqueness** of the result under the full contract: reduced
   below to one exact shape lemma (`RREFUniquenessObligation`),
   still OPEN. The row-space invariant that was missing is now
   proved (`spanW_rowEquivalent`): row-equivalent matrices whose
   rows are all at least `width` long have the same span of
   width-truncated rows. What remains is pure shape: two
   `RREFShape` matrices, well-formed at one width, same row count,
   same truncated span, are equal. That lemma is not proved here
   and no compact core-Lean proof was available in this pass
   (list-indexed pivot characterization); claiming uniqueness
   without it would repeat the error §D1b fences.
   `rref_conditional_uniqueness` remains conditional on an invariant
   hypothesis at least as strong as the conclusion;
   `rref_uniqueness_of_obligation` is conditional on the strictly
   smaller shape obligation.
5. **Production**: no algorithm in this module produces an RREF.
   The Python `_rref` in `docs/observation_construction.py` computes
   one over exact `Fraction`s and is regression-checked there, but
   it is not verified against `RREFContract` here; production ≠
   existence ≠ uniqueness.

Truncation subtlety the invariant must survive: `addScaleRow`
truncates via `zipWith`, and `RowEquivalent` is the symmetric
closure, so a path may pass through ragged matrices with rows
longer than `width`. It cannot pass through rows shorter than
`width` when an endpoint is well-formed at `width`
(`rowStep_length_ge` in both directions), and at width-truncation
every step is an ordinary row operation — which is why the
truncated span is invariant. The untruncated row space is not
stated, and not claimed, to be invariant. -/

/-- Checker completeness, stated exactly and NOT proved here. -/
def RREFCheckerComplete : Prop :=
  ∀ (M : Mat) (width : Nat), WellFormed M width → RREFShape M →
    verifyRREF M width = true

/-- Certificate existence for every well-formed source, stated
exactly and NOT proved here. -/
def RREFExistence : Prop :=
  ∀ (M : Mat) (width : Nat), WellFormed M width →
    Nonempty (RREFCert M width)

/-- Span of the width-truncated rows, as an inductive closure. -/
inductive SpanW (w : Nat) (M : Mat) : List ExactQ → Prop where
  | zero : SpanW w M (List.replicate w 0)
  | row {r : List ExactQ} (hr : r ∈ M) (hw : w ≤ r.length) :
      SpanW w M (r.take w)
  | add {u v : List ExactQ} (hu : SpanW w M u) (hv : SpanW w M v) :
      SpanW w M (List.zipWith (· + ·) u v)
  | smul (c : ExactQ) {u : List ExactQ} (hu : SpanW w M u) :
      SpanW w M (u.map (c * ·))

theorem spanW_length {w : Nat} {M : Mat} {v : List ExactQ}
    (h : SpanW w M v) : v.length = w := by
  induction h with
  | zero => simp
  | row hr hw => simp [List.length_take, hw]
  | add hu hv ihu ihv => simp [List.length_zipWith, ihu, ihv]
  | smul c hu ih => simp [ih]

/-- Transfer: if every truncated row of `M` lies in the span of
`N`, the whole span of `M` does. -/
theorem spanW_transfer {w : Nat} {M N : Mat} {v : List ExactQ}
    (hgen : ∀ r ∈ M, w ≤ r.length → SpanW w N (r.take w))
    (h : SpanW w M v) : SpanW w N v := by
  induction h with
  | zero => exact SpanW.zero
  | row hr hw => exact hgen _ hr hw
  | add hu hv ihu ihv => exact SpanW.add ihu ihv
  | smul c hu ih => exact SpanW.smul c ih

theorem mem_set_or_eq {M : Mat} {i : Nat} (hi : i < M.length)
    {s r : List ExactQ} (hr : r ∈ M) : r = M[i] ∨ r ∈ M.set i s := by
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  by_cases hki : k = i
  · subst hki; exact Or.inl hkr.symm
  · refine Or.inr ?_
    have hlen : k < (M.set i s).length := by
      rw [List.length_set]; exact hk
    have : (M.set i s)[k] = r := by
      rw [List.getElem_set]
      simp [Ne.symm hki, hkr]
    rw [← this]
    exact List.getElem_mem hlen

theorem getElem_mem_set_of_ne {M : Mat} {i k : Nat}
    (hk : k < M.length) (hki : k ≠ i) (s : List ExactQ) :
    M[k] ∈ M.set i s := by
  have hlen : k < (M.set i s).length := by
    rw [List.length_set]; exact hk
  have h : (M.set i s)[k] = M[k] := by
    rw [List.getElem_set]
    simp [Ne.symm hki]
  rw [← h]
  exact List.getElem_mem hlen

theorem zipWith_add_smul_cancel {u v : List ExactQ}
    (h : u.length = v.length) (c : ExactQ) :
    List.zipWith (· + ·) (List.zipWith (fun x y => x + c * y) u v)
      (v.map ((-c) * ·)) = u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.zipWith_cons_cons, List.map_cons,
        List.length_cons, Nat.succ.injEq] at h ⊢
      rw [ih h]
      congr 1
      grind

theorem mem_swapRows_iff {M : Mat} {i j : Nat} {r : List ExactQ} :
    r ∈ swapRows M i j ↔ r ∈ M := by
  unfold swapRows
  split
  · rename_i ri rj hi hj
    have hii : i < M.length := by
      by_cases hcon : i < M.length
      · exact hcon
      · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hcon)] at hi
        cases hi
    have hjj : j < M.length := by
      by_cases hcon : j < M.length
      · exact hcon
      · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hcon)] at hj
        cases hj
    have hri : ri = M[i] := by
      rw [List.getElem?_eq_getElem hii] at hi
      exact (Option.some.inj hi).symm
    have hrj : rj = M[j] := by
      rw [List.getElem?_eq_getElem hjj] at hj
      exact (Option.some.inj hj).symm
    constructor
    · intro hr
      rcases List.mem_or_eq_of_mem_set hr with hr | rfl
      · rcases List.mem_or_eq_of_mem_set hr with hr | rfl
        · exact hr
        · rw [hrj]; exact List.getElem_mem hjj
      · rw [hri]; exact List.getElem_mem hii
    · intro hr
      obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
      by_cases hki : k = i
      · have hr_eq : r = ri := by
          have h1 : M[k]? = some r := by
            rw [List.getElem?_eq_getElem hk, hkr]
          rw [hki, hi] at h1
          exact (Option.some.inj h1).symm
        rw [hr_eq]
        exact List.mem_set (by simp [List.length_set, hjj]) _
      · by_cases hkj : k = j
        · have hr_eq : r = rj := by
            have h1 : M[k]? = some r := by
              rw [List.getElem?_eq_getElem hk, hkr]
            rw [hkj, hj] at h1
            exact (Option.some.inj h1).symm
          rw [hr_eq]
          by_cases hij : i = j
          · have hrirj : ri = rj := by
              rw [hij, hj] at hi
              exact (Option.some.inj hi).symm
            rw [← hrirj]
            exact List.mem_set (by rw [List.length_set]; exact hjj) _
          · have h1 : (M.set i rj)[i]'(by rw [List.length_set]; exact hii) = rj := by
              rw [List.getElem_set]; simp
            have h2 := getElem_mem_set_of_ne
              (M := M.set i rj) (i := j) (k := i)
              (by simp [List.length_set, hii]) hij ri
            rw [h1] at h2
            exact h2
        · have h2 : (M.set i rj)[k]'(by rw [List.length_set]; exact hk) = r := by
            rw [List.getElem_set, if_neg (Ne.symm hki), hkr]
          have h3 := getElem_mem_set_of_ne
            (M := M.set i rj) (i := j) (k := k)
            (by rw [List.length_set]; exact hk) hkj ri
          rwa [h2] at h3
  · exact Iff.rfl

/-- One row step preserves the row-length lower bound, in both
directions. Forward: swap permutes, scale preserves length, add
truncates to the minimum of two lengths already ≥ `w`. Backward:
the truncated result row still has length ≥ `w`, so both of its
inputs did too — a path between width-`w` endpoints never dips
below width `w`, however ragged it gets above it. -/
theorem rowStep_length_ge {w : Nat} {M N : Mat}
    (h : RowStep M N) :
    ((∀ r ∈ M, w ≤ r.length) → ∀ r ∈ N, w ≤ r.length) ∧
    ((∀ r ∈ N, w ≤ r.length) → ∀ r ∈ M, w ≤ r.length) := by
  cases h with
  | swap i j =>
    constructor <;> intro hlen r hr
    · exact hlen r (mem_swapRows_iff.mp hr)
    · exact hlen r (mem_swapRows_iff.mpr hr)
  | scale i c hc =>
    by_cases hii : i < M.length
    · have hN : scaleRow M i c = M.set i (M[i].map (c * ·)) := by
        unfold scaleRow
        rw [List.getElem?_eq_getElem hii]
      constructor
      · intro hlen r hr
        rw [hN] at hr
        rcases List.mem_or_eq_of_mem_set hr with hr | rfl
        · exact hlen r hr
        · simp [hlen M[i] (List.getElem_mem hii)]
      · intro hlen r hr
        rcases mem_set_or_eq hii hr with rfl | hr
        · have := hlen _ (by rw [hN]; exact List.mem_set hii _)
          simpa using this
        · exact hlen r (by rw [hN]; exact hr)
    · have hN : scaleRow M i c = M := by
        unfold scaleRow
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hii)]
      rw [hN]
      exact ⟨fun hlen => hlen, fun hlen => hlen⟩
  | add i j c hij =>
    by_cases hii : i < M.length
    · by_cases hjj : j < M.length
      · have hN : addScaleRow M i j c =
            M.set i (List.zipWith (fun x y => x + c * y) M[i] M[j]) := by
          unfold addScaleRow
          rw [List.getElem?_eq_getElem hii,
            List.getElem?_eq_getElem hjj]
        constructor
        · intro hlen r hr
          rw [hN] at hr
          rcases List.mem_or_eq_of_mem_set hr with hr | rfl
          · exact hlen r hr
          · simp only [List.length_zipWith]
            exact Nat.le_min.mpr
              ⟨hlen M[i] (List.getElem_mem hii),
               hlen M[j] (List.getElem_mem hjj)⟩
        · intro hlen r hr
          rcases mem_set_or_eq hii hr with rfl | hr
          · have hnew := hlen _ (by rw [hN]; exact List.mem_set hii _)
            simp only [List.length_zipWith] at hnew
            exact Nat.le_trans hnew (Nat.min_le_left _ _)
          · exact hlen r (by rw [hN]; exact hr)
      · have hN : addScaleRow M i j c = M := by
          unfold addScaleRow
          rw [List.getElem?_eq_getElem hii,
            List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hjj)]
        rw [hN]
        exact ⟨fun hlen => hlen, fun hlen => hlen⟩
    · have hN : addScaleRow M i j c = M := by
        unfold addScaleRow
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hii)]
      rw [hN]
      exact ⟨fun hlen => hlen, fun hlen => hlen⟩

/-- One row step preserves the truncated span, given the length
lower bound on both sides. -/
theorem spanW_rowStep {w : Nat} {M N : Mat} (h : RowStep M N)
    (hM : ∀ r ∈ M, w ≤ r.length) (hN : ∀ r ∈ N, w ≤ r.length)
    (v : List ExactQ) : SpanW w M v ↔ SpanW w N v := by
  cases h with
  | swap i j =>
    constructor <;> apply spanW_transfer <;> intro r hr hrw
    · exact SpanW.row (mem_swapRows_iff.mpr hr) hrw
    · exact SpanW.row (mem_swapRows_iff.mp hr) hrw
  | scale i c hc =>
    by_cases hii : i < M.length
    · have hNeq : scaleRow M i c = M.set i (M[i].map (c * ·)) := by
        unfold scaleRow
        rw [List.getElem?_eq_getElem hii]
      constructor
      · apply spanW_transfer
        intro r hr hrw
        rcases mem_set_or_eq hii hr with rfl | hr
        · have hgen : SpanW w (scaleRow M i c)
              ((M[i].map (c * ·)).take w) :=
            SpanW.row (by rw [hNeq]; exact List.mem_set hii _)
              (by simp [hM M[i] (List.getElem_mem hii)])
          have hsmul := SpanW.smul c⁻¹ hgen
          have heq : ((M[i].map (c * ·)).take w).map (c⁻¹ * ·) =
              M[i].take w := by
            rw [← List.map_take, List.map_map]
            have : (fun x => c⁻¹ * (c * x)) = id := by
              funext x
              simp [← Rat.mul_assoc, Rat.inv_mul_cancel c hc]
            simp [Function.comp_def, this]
          rwa [heq] at hsmul
        · exact SpanW.row (by rw [hNeq]; exact hr) hrw
      · apply spanW_transfer
        intro r hr hrw
        rw [hNeq] at hr
        rcases List.mem_or_eq_of_mem_set hr with hr | rfl
        · exact SpanW.row hr hrw
        · have hgen : SpanW w M (M[i].take w) :=
            SpanW.row (List.getElem_mem hii)
              (hM M[i] (List.getElem_mem hii))
          have hsmul := SpanW.smul c hgen
          rwa [List.map_take] at hsmul
    · have hNeq : scaleRow M i c = M := by
        unfold scaleRow
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hii)]
      rw [hNeq]
  | add i j c hij =>
    by_cases hii : i < M.length
    · by_cases hjj : j < M.length
      · have hNeq : addScaleRow M i j c =
            M.set i (List.zipWith (fun x y => x + c * y) M[i] M[j]) := by
          unfold addScaleRow
          rw [List.getElem?_eq_getElem hii,
            List.getElem?_eq_getElem hjj]
        have hlen_i : w ≤ M[i].length :=
          hM M[i] (List.getElem_mem hii)
        have hlen_j : w ≤ M[j].length :=
          hM M[j] (List.getElem_mem hjj)
        have htake_i : (M[i].take w).length = w := by
          simp [List.length_take, hlen_i]
        have htake_j : (M[j].take w).length = w := by
          simp [List.length_take, hlen_j]
        have hnew_mem : List.zipWith (fun x y => x + c * y) M[i] M[j] ∈
            addScaleRow M i j c := by
          rw [hNeq]; exact List.mem_set hii _
        have hnew_len : w ≤ (List.zipWith (fun x y => x + c * y)
            M[i] M[j]).length :=
          hN _ hnew_mem
        have hj_mem_N : M[j] ∈ addScaleRow M i j c := by
          rw [hNeq]
          exact getElem_mem_set_of_ne hjj (Ne.symm hij) _
        constructor
        · apply spanW_transfer
          intro r hr hrw
          rcases mem_set_or_eq hii hr with rfl | hr
          · have hgen_new : SpanW w (addScaleRow M i j c)
                ((List.zipWith (fun x y => x + c * y) M[i] M[j]).take w) :=
              SpanW.row hnew_mem hnew_len
            have hgen_j : SpanW w (addScaleRow M i j c) (M[j].take w) :=
              SpanW.row hj_mem_N hlen_j
            have hsum := SpanW.add hgen_new (SpanW.smul (-c) hgen_j)
            have heq : List.zipWith (· + ·)
                ((List.zipWith (fun x y => x + c * y) M[i] M[j]).take w)
                ((M[j].take w).map ((-c) * ·)) = M[i].take w := by
              rw [List.take_zipWith]
              exact zipWith_add_smul_cancel
                (by rw [htake_i, htake_j]) c
            rwa [heq] at hsum
          · exact SpanW.row (by rw [hNeq]; exact hr) hrw
        · apply spanW_transfer
          intro r hr hrw
          rw [hNeq] at hr
          rcases List.mem_or_eq_of_mem_set hr with hr | rfl
          · exact SpanW.row hr hrw
          · have hgen_i : SpanW w M (M[i].take w) :=
              SpanW.row (List.getElem_mem hii) hlen_i
            have hgen_j : SpanW w M (M[j].take w) :=
              SpanW.row (List.getElem_mem hjj) hlen_j
            have hsum := SpanW.add hgen_i (SpanW.smul c hgen_j)
            have heq : List.zipWith (· + ·) (M[i].take w)
                ((M[j].take w).map (c * ·)) =
                (List.zipWith (fun x y => x + c * y) M[i] M[j]).take w := by
              rw [List.zipWith_map_right, ← List.take_zipWith]
            rwa [heq] at hsum
      · have hNeq : addScaleRow M i j c = M := by
          unfold addScaleRow
          rw [List.getElem?_eq_getElem hii,
            List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hjj)]
        rw [hNeq]
    · have hNeq : addScaleRow M i j c = M := by
        unfold addScaleRow
        rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hii)]
      rw [hNeq]

/-- **Row-space invariant**: row-equivalent matrices with all rows
at least `w` long at the source have all rows at least `w` long at
the target and the same truncated span. This is the invariant
§D1b recorded as missing; it is proved here for the truncated
span, which is the span the width-`width` contract can see. -/
theorem spanW_rowEquivalent {w : Nat} {M N : Mat}
    (h : RowEquivalent M N) (hM : ∀ r ∈ M, w ≤ r.length) :
    (∀ r ∈ N, w ≤ r.length) ∧
    ∀ v, SpanW w M v ↔ SpanW w N v := by
  induction h with
  | stay => exact ⟨hM, fun _ => Iff.rfl⟩
  | step hpath hstep ih =>
    obtain ⟨hlen_mid, hspan_mid⟩ := ih
    cases hstep with
    | inl hstep =>
      have hlen := (rowStep_length_ge hstep).1 hlen_mid
      exact ⟨hlen, fun v => (hspan_mid v).trans
        (spanW_rowStep hstep hlen_mid hlen v)⟩
    | inr hstep =>
      have hlen := (rowStep_length_ge hstep).2 hlen_mid
      exact ⟨hlen, fun v => (hspan_mid v).trans
        (spanW_rowStep hstep hlen hlen_mid v).symm⟩

/-- The exact remaining uniqueness obligation, pure shape: two
RREF-shape matrices, well-formed at one width, same row count,
same truncated span, are equal. OPEN — not proved in this module. -/
def RREFUniquenessObligation : Prop :=
  ∀ (width : Nat) (R S : Mat), RREFShape R → RREFShape S →
    WellFormed R width → WellFormed S width →
    R.length = S.length →
    (∀ v, SpanW width R v ↔ SpanW width S v) → R = S

/-- Uniqueness of the certificate result, conditional on exactly
the shape obligation above. The invariant and row-count inputs
are discharged here (`spanW_rowEquivalent`,
`rowEquivalent_length`); nothing else is assumed. -/
theorem rref_uniqueness_of_obligation
    (hob : RREFUniquenessObligation)
    {source : Mat} {width : Nat} (c₁ c₂ : RREFCert source width) :
    c₁.result = c₂.result := by
  have hderiv : RowEquivalent c₁.result c₂.result :=
    rowEquivalent_trans (rowEquivalent_symm c₁.derivation)
      c₂.derivation
  have hlen₁ : ∀ r ∈ c₁.result, width ≤ r.length :=
    fun r hr => Nat.le_of_eq (c₁.resultWidth r hr).symm
  obtain ⟨-, hspan⟩ := spanW_rowEquivalent hderiv hlen₁
  exact hob width c₁.result c₂.result c₁.shape c₂.shape
    c₁.resultWidth c₂.resultWidth
    (rowEquivalent_length hderiv).symm hspan

end One.DifferentialAudit

#print axioms One.DifferentialAudit.cert_iff_contract
#print axioms One.DifferentialAudit.rref_sep_wellformed_not_shape
#print axioms One.DifferentialAudit.rref_sep_shape_not_wellformed
#print axioms One.DifferentialAudit.rref_sep_rowEquiv_not_wellformed
#print axioms One.DifferentialAudit.rref_sep_rowEquiv_not_shape
#print axioms One.DifferentialAudit.rref_sep_uniqueness
#print axioms One.DifferentialAudit.rref_derivation_not_canonical
#print axioms One.DifferentialAudit.rref_algorithm_to_cert
#print axioms One.DifferentialAudit.rref_certs_to_algorithm
#print axioms One.DifferentialAudit.verifyRREF_sound
#print axioms One.DifferentialAudit.rref_sep_verification
#print axioms One.DifferentialAudit.inU_length_of_generators
#print axioms One.DifferentialAudit.union_closure_contract
#print axioms One.DifferentialAudit.min_succ_mul_owner
#print axioms One.DifferentialAudit.reader_mark_empty
#print axioms One.DifferentialAudit.sepA_isMaximal
#print axioms One.DifferentialAudit.sepB_isMaximal
#print axioms One.DifferentialAudit.sep_no_common_upper_bound
#print axioms One.DifferentialAudit.sep_maximal_not_greatest
#print axioms One.DifferentialAudit.eq_greatest_opposite_order
#print axioms One.DifferentialAudit.maximal_vs_greatest_contract
#print axioms One.DifferentialAudit.naive_maximal_not_congruence
#print axioms One.DifferentialAudit.flip_no_measure
#print axioms One.DifferentialAudit.chsh_contract
#print axioms One.DifferentialAudit.ragged_add_truncates
#print axioms One.DifferentialAudit.oob_steps_are_identity
#print axioms One.DifferentialAudit.scale_by_zero_would_collapse
#print axioms One.DifferentialAudit.shape_admits_ragged
#print axioms One.DifferentialAudit.shape_not_unique_rowcount
#print axioms One.DifferentialAudit.shape_not_unique_same_dims
#print axioms One.DifferentialAudit.rowEquivalent_length
#print axioms One.DifferentialAudit.inU_width_leak
#print axioms One.DifferentialAudit.inU_no_complement
#print axioms One.DifferentialAudit.min_mul_min_all
#print axioms One.DifferentialAudit.clip_sub_fails
#print axioms One.DifferentialAudit.term_depends_one
#print axioms One.DifferentialAudit.term_no_injective_pair
#print axioms One.DifferentialAudit.commutation_of_image_preserving
#print axioms One.DifferentialAudit.retraction_without_commutation
#print axioms One.DifferentialAudit.no_reader_empty_at_all
#print axioms One.DifferentialAudit.natural_reader_iff_nonempty
#print axioms One.DifferentialAudit.edgeSym_irrefl_symm_not_cotrans
#print axioms One.DifferentialAudit.edgeDir_irrefl_cotrans_not_symm
#print axioms One.DifferentialAudit.apartFst_cotrans_not_tight
#print axioms One.DifferentialAudit.orientation_lost_by_symmetrization
#print axioms One.DifferentialAudit.sep_no_greatest
#print axioms One.DifferentialAudit.sepA_maximal
#print axioms One.DifferentialAudit.naive_repair_three_elements
#print axioms One.DifferentialAudit.chsh_deterministic_bound
#print axioms One.DifferentialAudit.pr_chsh_four
#print axioms One.DifferentialAudit.pr_no_signalling
#print axioms One.DifferentialAudit.flat_twin_discrepancy
#print axioms One.DifferentialAudit.observational_maximal_not_algebraic
#print axioms One.DifferentialAudit.conditional_uniqueness_not_existence
#print axioms One.DifferentialAudit.rref_conditional_uniqueness
#print axioms One.DifferentialAudit.verify_rejection_not_no_cert
#print axioms One.DifferentialAudit.word_norm_observational_vs_algebraic
#print axioms One.DifferentialAudit.spanW_rowEquivalent
#print axioms One.DifferentialAudit.rref_uniqueness_of_obligation
#print axioms One.DifferentialAudit.spanW_rowStep
#print axioms One.DifferentialAudit.rowStep_length_ge
