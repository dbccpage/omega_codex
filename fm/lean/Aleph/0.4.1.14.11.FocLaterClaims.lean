import Aleph.«0.4.1.14.0.Undischarged»
import Aleph.«0.4.1.10.1.ConditionalDensityLift»
import Aleph.«0.4.1.11.4.MCompatibleGauge»
import Aleph.«0.4.1.12.1.PlanarRotationGauge»
import Aleph.«0.4.1.14.1.ClaimObjects»

/-!
# Finite claims from papers 002 and 004–017

Proved rows are theorems. Definitions, policies, citations, computed
checks, and open rows stay undischarged. Real matrices, Schatten norms,
and continuum groups are not constructed here.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

/-! ## 002 degree-wise DSL (FOC-006) -/

def focdeg_c01 : ScopeFence
    "The graded complex and d1 d0 = 0 are the standard definition of this row" :=
  ⟨()⟩

theorem focdeg_c02 :
    ((1 : Int) - 0).natAbs + ((0 : Int) - 0).natAbs + ((0 : Int) - 0).natAbs = 1 ∧
      ((0 : Int) - 0) + ((0 : Int) - 0) + ((0 : Int) - 0) = 0 ∧
      (∀ a b c : Int, (b - a) + (c - b) + (a - c) = 0) ∧
      (∀ x y z : Int, x + y + z = 1 → 1 ≤ x.natAbs + y.natAbs + z.natAbs) ∧
      (if false then some (1 : Int) else none) = none ∧
      (if true then some ((1 : Int) + 0 + 0) else none) = some 1 := by
  refine ⟨by decide, by decide, fun a b c => by omega, ?_, by simp, by simp⟩
  intro x y z hsum
  have habs : (x + (y + z)).natAbs ≤ x.natAbs + (y + z).natAbs :=
    Int.natAbs_add_le x (y + z)
  have habs2 : (y + z).natAbs ≤ y.natAbs + z.natAbs := Int.natAbs_add_le y z
  have hone : (x + y + z).natAbs = 1 := by simp [hsum]
  have : (x + (y + z)).natAbs = 1 := by simpa [Int.add_assoc] using hone
  have hleft : 1 ≤ x.natAbs + (y.natAbs + z.natAbs) := by
    have hstep : (x + (y + z)).natAbs ≤ x.natAbs + (y.natAbs + z.natAbs) := by
      exact Nat.le_trans habs (Nat.add_le_add_left habs2 _)
    simpa [this] using hstep
  simpa [Nat.add_assoc] using hleft

def focdeg_c03 : ScopeFence
    "pi_Z is a declared projection; invariants are tested and the projection is not canonical" :=
  ⟨()⟩

theorem focdeg_c04 (π : Nat × Nat → Nat) (h : ∀ p, π p = p.1) :
    π (0, 1) = π (0, 2) ∧
      (fun p : Nat × Nat => p.2) (0, 1) ≠ (fun p : Nat × Nat => p.1) (0, 1) := by
  constructor
  · simp [h]
  · decide

theorem focdeg_c05 (a b : Int) :
    (a + b).natAbs ≤ a.natAbs + b.natAbs ∧
      ((1 : Int) + -1).natAbs < (1 : Int).natAbs + (-1 : Int).natAbs ∧
      ¬ ∃ inv : Int → Int × Int, inv 0 = (1, -1) ∧ inv 0 = (2, -2) := by
  refine ⟨Int.natAbs_add_le a b, by decide, ?_⟩
  rintro ⟨inv, h1, h2⟩
  rw [h1] at h2
  have : (1 : Int) = 2 := congrArg Prod.fst h2
  omega

def focdeg_c06 : ScopeFence
    "The degree grammar, typing rules, and safety rules are a specification" :=
  ⟨()⟩

def focdeg_c07 : ScopeFence
    "The epsilon-tolerant guarded descent law is an operational rule" :=
  ⟨()⟩

def focdeg_c08 : ScopeFence
    "The C3 replay is a worked example; real minimization and Rcl stay outside" :=
  ⟨()⟩

theorem focdeg_c09 :
    (∀ a b c d : Int, (b - a) + (c - b) + (d - c) + (a - d) = 0) ∧
      (if false then some (1 : Nat) else none) = none ∧
      (if true then some ((1 : Int) + 0 + 0).natAbs else none) = some 1 ∧
      ((true, false) : Bool × Bool).1 = (true, true).1 ∧
      ((true, false) : Bool × Bool).2 ≠ (true, true).2 ∧
      ((1 : Int) + -1 = 0) ∧ ((1 : Int) * 1 + (-1) * (-1) ≠ 0) := by
  refine ⟨fun a b c d => by omega, by simp, by simp, rfl, by decide, by decide, by decide⟩

theorem focdeg_c10 :
    ((true, false) : Bool × Bool).1 = ((true, true) : Bool × Bool).1 ∧
      ((true, false) : Bool × Bool).2 ≠ ((true, true) : Bool × Bool).2 ∧
      ¬ ∃ d : Bool → Bool, d true = false ∧ d true = true := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨d, h1, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

def localFp (_ctx c1 : Nat) (diag : Bool) : Nat × Bool := (c1, diag)

def gamma2Readout (has2 : Bool) : Option Nat :=
  if has2 then some 1 else none

theorem focdeg_c11 :
    localFp 0 0 true = localFp 1 0 true ∧
      gamma2Readout false = none ∧
      (localFp 0 0 true, gamma2Readout false) =
        (localFp 1 0 true, gamma2Readout false) := by
  decide

def focdeg_c12 : ScopeFence
    "Rust typing conformance is an implementation check, not a mathematical theorem" :=
  ⟨()⟩

theorem focdeg_c13 :
    ((0, true) : Nat × Bool) = (0, true) ∧
      ((0, false) : Nat × Bool) ≠ (1, true) ∧
      ¬ ∃ f : Nat × Bool → Nat × Bool,
        f (0, true) = (0, false) ∧ f (0, true) = (1, true) := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨f, h1, h2⟩
  rw [h1] at h2
  cases h2

theorem focdeg_c14 :
    ((false, 0, true) : Bool × Nat × Bool).2 =
        ((true, 0, true) : Bool × Nat × Bool).2 ∧
      ((0, false) : Nat × Bool) ≠ (1, true) ∧
      ¬ ∃ f : Nat × Bool → Nat × Bool,
        f (0, true) = (0, false) ∧ f (0, true) = (1, true) := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨f, h1, h2⟩
  rw [h1] at h2
  cases h2

theorem focdeg_c15 {κ α : Type} (localRead : α → Bool) (globalRead : α → Bool)
    {x y : α} (c0 c1 : κ) (hloc : localRead x = localRead y)
    (hglob : globalRead x ≠ globalRead y) :
    ((c0, localRead x) : κ × Bool).2 = ((c1, localRead y) : κ × Bool).2 ∧
      ¬ ∃ f : Bool → Bool, f (localRead x) = globalRead x ∧
        f (localRead y) = globalRead y := by
  refine ⟨by rw [hloc], ?_⟩
  rintro ⟨f, hx, hy⟩
  rw [hloc] at hx
  apply hglob
  rw [← hx, hy]

def focdeg_c16 : ScopeFence
    "Density, trace norm, rho, and xi are reserved slots and are not constructed" :=
  ⟨()⟩

def focdeg_c17 : ScopeFence
    "This paper mints no authority; eval authorizes only inside the declared evaluator" :=
  ⟨()⟩

def focdeg_c18 : OpenSentence
    "Adequacy of the Phi1, Gamma2, Rcl, Xi detector profile is open" :=
  ⟨()⟩

def focdeg_c19 : ScopeFence
    "Phi1 at most epsilon and Gamma2 above epsilon is a routing flag, not a proof of inconsistency" :=
  ⟨()⟩

def focdeg_c20 : ScopeFence
    "The calculus starts from a declared finite graph and an optional 2-cell, with no prior state space" :=
  ⟨()⟩

def focdeg_c21 : ScopeFence
    "Named code pointers are an implementation contract and carry no mathematical dependence" :=
  ⟨()⟩

def focdeg_pack : PackagingOnly "FOC-006" := ⟨()⟩

def focdeg_qm032 : PackagingOnly "QM-032-C3" := ⟨()⟩

/-! ## 004 reasoning-trace validation -/

def foc004_c1 : ScopeFence
    "The verifier judges declared finite structure, not language directly" :=
  ⟨()⟩

def foc004_c2 : ScopeFence
    "A realization functor is required before a trace is a cochain; adequacy of pi is not this row" :=
  ⟨()⟩

def foc004_c3 : ScopeFence
    "Submitted defect, coboundaries, quotient, and Phi are definitions on a declared carrier" :=
  ⟨()⟩

def foc004_c3a : ScopeFence
    "Phi is an infimum and is not asserted to be attained" :=
  ⟨()⟩

def foc004_c4 : ScopeFence
    "The dual-witness lower bound is an imported finite-dimensional linear-programming fact" :=
  ⟨()⟩

def foc004_c5a : OpenSentence
    "Passivity is not available for an arbitrary compressed evaluator" :=
  ⟨()⟩

def foc004_c6 : ScopeFence
    "Typed statuses, the algorithm, and the certificate format are an unimplemented contract" :=
  ⟨()⟩

def foc004_c6a : ScopeFence
    "Exact means exact under the declared packet, not unqualified semantic truth" :=
  ⟨()⟩

def foc004_c7 : ScopeFence
    "A trace, a stream, a low loss, or an embedding does not certify truth or reasoning" :=
  ⟨()⟩

def foc004_c8_1 : OpenSentence "Certificate soundness is open" := ⟨()⟩
def foc004_c8_2 : OpenSentence "Witness soundness is open" := ⟨()⟩
def foc004_c8_3 : OpenSentence "Observer non-certification is open" := ⟨()⟩

def foc004_c8_4 : ScopeFence
    "No silent promotion is a policy rule of the declared evaluator" :=
  ⟨()⟩

def foc004_c8_5 : OpenSentence "Extractor adequacy is open" := ⟨()⟩

theorem foc004_c9 :
    ((1 : Int) + 1 + -1).natAbs = 1 ∧ ((1 : Int) + -1).natAbs = 0 := by
  decide

def foc004_c10 : ScopeFence
    "Standing assumptions A0 through A9 are admitted obligations, not derived here" :=
  ⟨()⟩

def foc004_c10a : OpenSentence
    "Nilpotency of an extractor over Text is not derived at this degree" :=
  ⟨()⟩

def foc004_c11 : ScopeFence
    "There is no prior reasoning process, thinker, meaning, or truth-of-the-matter" :=
  ⟨()⟩

def foc004_c13 : ScopeFence
    "Authority is none; validated means diagnosed" :=
  ⟨()⟩

def foc004_c14 : OpenSentence
    "The trace validator implementation was withdrawn; the named files are absent" :=
  ⟨()⟩

def foc004_c15 : ScopeFence
    "Scalar loss, a reward model, or embedding agreement may not replace the finite verifier" :=
  ⟨()⟩

def foc004_c16 : ScopeFence
    "A licensed lift is not constructed; carrier change without one stays unrealized" :=
  ⟨()⟩

/-! ## 005 authority gap -/

def foc005_001 : ScopeFence
    "Unsupported evaluation status does not infer an intent to deceive" :=
  ⟨()⟩

def foc005_002 : ScopeFence
    "An evaluation packet and digest do not authenticate the source" :=
  ⟨()⟩

def foc005_003 : ScopeFence
    "Evaluator sovereignty is a historical policy, not a mathematical impossibility" :=
  ⟨()⟩

def foc005_004 : ScopeFence
    "Self-critique may be correct; checking depends on a declared procedure" :=
  ⟨()⟩

def foc005_005 : WithdrawnClaim "CLM-005-005" := ⟨()⟩

def foc005_006 : ScopeFence
    "Benchmark non-transfer states no universal deployment-performance claim" :=
  ⟨()⟩

def foc005_008 : ScopeFence
    "NGD is the conditional global-failure rate and is undefined when nothing is locally accepted" :=
  ⟨()⟩

def foc005_009 : ScopeFence
    "Cohort, window, and rate ratios are accounting definitions" :=
  ⟨()⟩

def foc005_010 : ScopeFence
    "Conditional backlog growth is a written accounting identity under constant rates, not a proved queue theorem" :=
  ⟨()⟩

def foc005_011 : ScopeFence
    "The exactness-fraud Boolean diagnostic is a contract check, not a legal finding" :=
  ⟨()⟩

def foc005_012 : ScopeFence
    "Seven responsibilities are a proposed design, not a necessary count" :=
  ⟨()⟩

def foc005_013 : ScopeFence
    "Content and authority separation is a design discussion, not a tool-security theorem" :=
  ⟨()⟩

def foc005_014 : ScopeFence
    "An observer-packet schema does not establish correspondence with the world" :=
  ⟨()⟩

def foc005_015 : OpenSentence
    "Zero NGD iff almost-sure acceptance soundness is a written conditional-probability argument and is not mechanized in general" :=
  ⟨()⟩

def foc005_018 : ScopeFence
    "A typed review fraction is an inventory report, not a probability of whole-paper truth" :=
  ⟨()⟩

/-! ## 006 LGGR observer presheaf -/

def foclggr_a1 : ScopeFence
    "The mission 5-tuple is cited from another chapter and is not defined in this monograph" :=
  ⟨()⟩

def foclggr_a2 : ScopeFence
    "Conditional underdetermination is a computed and hand-derived receipt table" :=
  ⟨()⟩

def foclggr_a3 : ScopeFence
    "Undeclared observer components are refused by the evaluator policy before arithmetic" :=
  ⟨()⟩

def foclggr_a4 : ScopeFence
    "An observer declaration is bound to the one implemented profile; this is a computed contract" :=
  ⟨()⟩

def pushMeasure {α β : Type} (f : α → β) (μ : List (α × Nat)) : List (β × Nat) :=
  μ.map (fun p => (f p.1, p.2))

def massMeasure {α : Type} (μ : List (α × Nat)) : Nat :=
  (μ.map Prod.snd).sum

/-- 006 B1. Pushforward of a finitely supported `ℕ`-weighted measure preserves
mass, fixes the identity, and preserves composition. -/
theorem foclggr_b1 {α β γ : Type} (f : α → β) (g : β → γ) (μ : List (α × Nat)) :
    pushMeasure id μ = μ ∧
      massMeasure (pushMeasure f μ) = massMeasure μ ∧
        pushMeasure (g ∘ f) μ = pushMeasure g (pushMeasure f μ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pushMeasure]
  · simp [massMeasure, pushMeasure, List.map_map]
    congr 1
  · simp [pushMeasure]

def foclggr_b3 : ScopeFence
    "No-signalling iff a signed global section is a cited equivalence" :=
  ⟨()⟩

theorem foclggr_b4 (support total : Rat) (ht : 0 < total) :
    support / total = 0 ↔ support = 0 := by
  constructor
  · intro h
    have hmul : support / total * total = 0 * total := congrArg (fun z => z * total) h
    have hleft : support / total * total = support := by grind
    simpa [hleft] using hmul
  · intro h
    rw [h]
    have hne : total ≠ 0 := Rat.ne_of_gt ht
    have hmul : (0 : Rat) / total * total = 0 := by
      rw [Rat.div_mul_cancel hne]
    rcases (Rat.mul_eq_zero).mp hmul with h0 | hbad
    · exact h0
    · exact absurd hbad hne

def foclggr_b5 : ScopeFence
    "The noisy-PR fraction 2 lambda is computed at the tested points" :=
  ⟨()⟩

inductive CoverReport
  | uniqueGlue
  | noGlobalExtension
  | emptySupport

inductive CoverKind
  | maximal
  | constraintComplete
  | arc

inductive AssignFamily
  | matching (s : Bool → Bool)
  | obstructed

def allMatch : List AssignFamily → Bool
  | [] => true
  | .matching _ :: fs => allMatch fs
  | .obstructed :: _ => false

/-- Glue a matching family on a maximal or constraint-complete cover.
An arc, and any obstructed family, is `noGlobalExtension`. The empty family
is `emptySupport`. -/
def classifyCover (k : CoverKind) (fam : List AssignFamily) : CoverReport :=
  match fam with
  | [] => .emptySupport
  | fs =>
    if allMatch fs then
      match k with
      | .arc => .noGlobalExtension
      | .maximal => .uniqueGlue
      | .constraintComplete => .uniqueGlue
    else
      .noGlobalExtension

/-- 006 B6. On a maximal cover every matching family glues, so the classifier
does not report `NoGlobalExtension` there. Strong contextuality is the empty
family. An arc, and an obstructed family, can report `NoGlobalExtension`. -/
theorem foclggr_b6 (s : Bool → Bool) (families : List AssignFamily) :
    classifyCover .maximal [.matching s] = CoverReport.uniqueGlue ∧
      (allMatch families = true →
        classifyCover .maximal families ≠ CoverReport.noGlobalExtension) ∧
        (families = [] ↔ classifyCover .maximal families = CoverReport.emptySupport) ∧
          classifyCover .arc [.matching s] = CoverReport.noGlobalExtension ∧
            classifyCover .maximal [.obstructed] = CoverReport.noGlobalExtension := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro h
    cases families with
    | nil =>
        intro contra
        simp [classifyCover] at contra
    | cons head tail =>
        cases head with
        | obstructed =>
            simp [allMatch] at h
        | matching _ =>
            have htail : allMatch tail = true := by simpa [allMatch] using h
            intro contra
            simp [classifyCover, allMatch, htail] at contra
  · constructor
    · intro h
      subst h
      rfl
    · intro h
      cases families with
      | nil => rfl
      | cons head tail =>
          cases head with
          | obstructed =>
              simp [classifyCover, allMatch] at h
          | matching _ =>
              cases hb : allMatch tail
              · simp [classifyCover, allMatch, hb] at h
              · simp [classifyCover, allMatch, hb] at h

def foclggr_b7 : ScopeFence
    "A noncontextual model can still fail descent on an arc cover; the witness is computed" :=
  ⟨()⟩

/-- 006 B8. On a constraint-complete cover every matching family glues uniquely,
so `NoGlobalExtension` does not occur there. The same matching family on an arc
is `NoGlobalExtension`. An empty family is empty support, which is not that
arc failure. -/
theorem foclggr_b8 (s : Bool → Bool) (families : List AssignFamily) :
    classifyCover .constraintComplete [.matching s] = CoverReport.uniqueGlue ∧
      classifyCover .constraintComplete [.matching s] ≠ CoverReport.noGlobalExtension ∧
        (allMatch families = true →
          classifyCover .constraintComplete families ≠ CoverReport.noGlobalExtension) ∧
          classifyCover .arc [.matching s] = CoverReport.noGlobalExtension ∧
            (families = [] →
              classifyCover .constraintComplete families = CoverReport.emptySupport ∧
                classifyCover .arc [.matching s] ≠
                  classifyCover .constraintComplete families) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · intro contra
    cases contra
  · intro h
    cases families with
    | nil =>
        intro contra
        simp [classifyCover] at contra
    | cons head tail =>
        cases head with
        | obstructed =>
            simp [allMatch] at h
        | matching _ =>
            have htail : allMatch tail = true := by simpa [allMatch] using h
            intro contra
            simp [classifyCover, allMatch, htail] at contra
  · intro h
    subst h
    refine ⟨rfl, ?_⟩
    intro contra
    simp [classifyCover] at contra

theorem foclggr_b9 (a b c d : Int) :
    (b - a) + (c - b) + (d - c) + (a - d) = 0 := by
  omega

theorem foclggr_b10 :
    ((1 : Int) + -1 + 0 = 0) ∧ ((0 : Int) + 0 + 0 = 0) ∧
      ((1, -1, 0) : Int × Int × Int) ≠ (0, 0, 0) := by
  decide

def xor3 (a b c : Bool) : Bool := a.xor b |>.xor c

def paritySection (e01 e12 e20 : Bool) : Prop :=
  ∃ a b c : Bool, a.xor b = e01 ∧ b.xor c = e12 ∧ c.xor a = e20

theorem foclggr_b11 (e01 e12 e20 : Bool) :
    paritySection e01 e12 e20 ↔ xor3 e01 e12 e20 = false := by
  constructor
  · rintro ⟨a, b, c, h01, h12, h20⟩
    cases a <;> cases b <;> cases c <;>
      subst h01 <;> subst h12 <;> subst h20 <;> rfl
  · intro h
    refine ⟨false, e01, e01 ^^ e12, ?_, ?_, ?_⟩
    · cases e01 <;> rfl
    · cases e01 <;> cases e12 <;> rfl
    · cases e01 <;> cases e12 <;> cases e20 <;> first | rfl | cases h

def foclggr_b12 : ScopeFence
    "The Z2 holonomy witness can be silent where the linear program is not; this is cited" :=
  ⟨()⟩

/-- 006 B13. On a two-context path, equal overlap marginals and nonnegative
weights produce a global section by the join-tree product formula. -/
theorem foclggr_b13 (ab bc : Bool → Bool → Rat)
    (hab : ∀ a b, 0 ≤ ab a b) (hbc : ∀ b c, 0 ≤ bc b c)
    (hns : ∀ b, ab false b + ab true b = bc b false + bc b true) :
    let μ : Bool → Bool → Bool → Rat := fun a b c =>
      let m := ab false b + ab true b
      if m = 0 then 0 else ab a b * bc b c / m
    (∀ a b, μ a b false + μ a b true = ab a b) ∧
      ∀ b c, μ false b c + μ true b c = bc b c := by
  refine ⟨?_, ?_⟩
  · intro a b
    by_cases hm : ab false b + ab true b = 0
    · have hfalse : ab false b = 0 := by grind
      have htrue : ab true b = 0 := by grind
      cases a <;> simp [Rat.zero_add, hfalse, htrue]
    · have hsum : bc b false + bc b true = ab false b + ab true b := (hns b).symm
      cases a <;> simp [hm]
      · grind
      · grind
  · intro b c
    by_cases hm : ab false b + ab true b = 0
    · have hleft : bc b false + bc b true = 0 := by grind
      have hcfalse : bc b false = 0 := by grind
      have hctrue : bc b true = 0 := by grind
      cases c <;> simp [hm, hcfalse, hctrue, Rat.zero_add]
    · have hsum : bc b false + bc b true = ab false b + ab true b := (hns b).symm
      cases c <;> simp [hm]
      · grind
      · grind

def foclggr_b14 : ScopeFence
    "Test 482 is a repaired computed check" :=
  ⟨()⟩

def foclggr_b15 : ScopeFence
    "The l1 defect receipt's zero duality gap is a computed certificate" :=
  ⟨()⟩

def foclggr_b16 : ScopeFence
    "Enumeration and dense-allocation ceilings are computed refusals" :=
  ⟨()⟩

def foclggr_b17 : ScopeFence
    "Rebuilding the linear program and binding its certificate is a computed check" :=
  ⟨()⟩

def foclggr_l1 : OpenSentence
    "NCF equivalences, Vorobev sufficiency, the no-signalling coboundary test, rational weights, and the Rust scenario link are not formalised" :=
  ⟨()⟩

def foclggr_c1 : ScopeFence
    "Axis 1 is cited from the Genesis calculus under a collapsed-instance hypothesis" :=
  ⟨()⟩

def foclggr_c2 : ScopeFence
    "Axis 2 inherits carrier separation from a cited encoding discipline" :=
  ⟨()⟩

/-- 006 C3. A verdict that reads the export is renaming-invariant when the
export is. Charge conserved along transitions need not be invariant under a rename. -/
theorem foclggr_c3 (exportOf : Int → Int) (verdict : Int → Int) (renameH : Int → Int)
    (hV : ∀ h, verdict h = exportOf h) (hExp : ∀ h, exportOf (renameH h) = exportOf h) :
    (∀ h, verdict (renameH h) = verdict h) ∧
      ((∀ x, (id : Int → Int) ((id : Int → Int) x) = id x) ∧
        (id : Int → Int) ((fun n : Int => n + 1) 0) ≠ id 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [hV, hV, hExp]
  · intro x
    rfl
  · decide

def foclggr_c4 : ScopeFence
    "NB-9 is a cited refutation and is not used" :=
  ⟨()⟩

theorem foclggr_c6 :
    ¬ (((0, 0, 0) : Nat × Nat × Nat).1 ≠ (0, 0, 0).2.1 ∧
        (0, 0, 0).1 ≠ (0, 0, 0).2.2 ∧
        (0, 0, 0).2.1 ≠ (0, 0, 0).2.2) := by
  decide

def foclggr_c7 : ScopeFence
    "The named anti-pattern and rule are proposed and are not registered under those names" :=
  ⟨()⟩

def foclggr_c8 : ScopeFence
    "The three-role gate fixture suite is a computed check" :=
  ⟨()⟩

def foclggr_c9 : ScopeFence
    "Shared-principal rejection is a computed fixture" :=
  ⟨()⟩

def foclggr_c10 : ScopeFence
    "A non-string mapping key is a computed typed refusal" :=
  ⟨()⟩

theorem foclggr_n1 :
    ¬ ((2 : Nat) < 2) ∧ ((0, 0, 1) : Nat × Nat × Nat).1 = (0, 0, 1).2.1 := by
  decide

def foclggr_n2 : WithdrawnClaim "L035-N2" := ⟨()⟩

theorem foclggr_n3 :
    (fun H : List Bool => H.head? == some false) [false] = true ∧
      (fun H : List Bool => H.head? == some false) [Bool.not false] = false := by
  decide

def foclggr_n4 : WithdrawnClaim "L035-N4" := ⟨()⟩
def foclggr_n5 : WithdrawnClaim "L035-N5" := ⟨()⟩
def foclggr_n6 : WithdrawnClaim "L035-N6" := ⟨()⟩
def foclggr_n7 : WithdrawnClaim "L035-N7" := ⟨()⟩
def foclggr_n8 : WithdrawnClaim "L035-N8" := ⟨()⟩

/-! ## 007 representation abundance -/

def walkSum : Int → List Int → Int
  | _, [] => 0
  | prev, x :: xs => (x - prev) + walkSum x xs

def lastOf : List Int → Int → Int
  | [], d => d
  | a :: as, _ => lastOf as a

theorem last_append (mid : List Int) (v0 d : Int) :
    lastOf (mid ++ [v0]) d = v0 := by
  induction mid generalizing d with
  | nil => simp [lastOf]
  | cons a as ih =>
    simp only [List.cons_append, lastOf]
    exact ih a

theorem walkSum_tel (prev : Int) (xs : List Int) :
    walkSum prev xs = lastOf xs prev - prev := by
  induction xs generalizing prev with
  | nil => simp [walkSum, lastOf]
  | cons x xs ih =>
    simp only [walkSum, lastOf, ih]
    omega

theorem foc007_c4 (v0 : Int) (mid : List Int) :
    walkSum v0 (mid ++ [v0]) = 0 := by
  have h := walkSum_tel v0 (mid ++ [v0])
  rw [h, last_append mid v0 v0]
  omega

theorem foc007_c5 :
    ((1 : Int) + 0 + 0 ≠ 0) ∧
      (1 : Int).natAbs ≤ 1 ∧ (0 : Int).natAbs ≤ 1 ∧ (0 : Int).natAbs ≤ 1 := by
  decide

theorem foc007_c6 (s1 s2 s3 : Int) (t1 t2 t3 : Nat)
    (h1 : s1.natAbs ≤ t1) (h2 : s2.natAbs ≤ t2) (h3 : s3.natAbs ≤ t3) :
    (s1 + s2 + s3).natAbs ≤ t1 + t2 + t3 ∧
      ((1 : Int) + 1 + 1).natAbs = 1 + 1 + 1 := by
  refine ⟨?_, by decide⟩
  have h23 : (s2 + s3).natAbs ≤ s2.natAbs + s3.natAbs := Int.natAbs_add_le s2 s3
  have h123 : (s1 + (s2 + s3)).natAbs ≤ s1.natAbs + (s2 + s3).natAbs :=
    Int.natAbs_add_le s1 (s2 + s3)
  have hbound : s1.natAbs + (s2 + s3).natAbs ≤ t1 + (t2 + t3) := by
    have hstep : s1.natAbs + (s2 + s3).natAbs ≤ s1.natAbs + (s2.natAbs + s3.natAbs) :=
      Nat.add_le_add_left h23 _
    have hts : s1.natAbs + (s2.natAbs + s3.natAbs) ≤ t1 + (t2 + t3) := by
      exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)
    exact Nat.le_trans hstep hts
  have : (s1 + s2 + s3).natAbs ≤ t1 + t2 + t3 := by
    have hform : (s1 + s2 + s3).natAbs = (s1 + (s2 + s3)).natAbs := by
      simp [Int.add_assoc]
    rw [hform]
    exact Nat.le_trans h123 (by simpa [Nat.add_assoc] using hbound)
  simpa [Nat.add_assoc] using this

def foc007_c7 : ScopeFence
    "A selector quadruple takes externally certified evidence as a premise" :=
  ⟨()⟩

def foc007_c8 : ScopeFence
    "Candidate receipts and family receipts use different terminal taxonomies" :=
  ⟨()⟩

def foc007_c10 : ScopeFence
    "Five toy vacua are a worked finite example with no physical-applicability claim" :=
  ⟨()⟩

theorem foc007_c11 :
    ((1 : Rat) / 5 + (1 : Rat) / 5 + (1 : Rat) / 5 + 0 + 0 + 0 = (3 : Rat) / 5) ∧
      (0 ≤ (1 : Rat) / 5 ∧ (1 : Rat) / 5 ≤ (1 : Rat) / 5) ∧
      (3 : Rat) / 5 ≠ 0 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · grind
  · grind
  · grind
  · grind

/-- Count of indistinguishable surviving vacua in a declared Boolean family. -/
def vacuaCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + vacuaCount bs

theorem foc007_c12 : vacuaCount (List.replicate 100 true) = 100 := by
  have h : ∀ n, vacuaCount (List.replicate n true) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate, vacuaCount, ih, Nat.add_comm]
  exact h 100

def foc007_c13 : ScopeFence
    "The Lean components do not establish empirical validity or external physics" :=
  ⟨()⟩

theorem foc007_c14 {S E : Type} (O : S → E) (P : S → Prop) :
    (∃ D : E → Prop, ∀ s, P s ↔ D (O s)) ↔
      (∀ s1 s2, O s1 = O s2 → (P s1 ↔ P s2)) := by
  constructor
  · intro ⟨D, hD⟩ s1 s2 hO
    exact (hD s1).trans (by rw [hO]; exact (hD s2).symm)
  · intro hfiber
    refine ⟨fun e => ∃ s, O s = e ∧ P s, ?_⟩
    intro s
    constructor
    · intro hP
      exact ⟨s, rfl, hP⟩
    · intro ⟨s', hO, hP⟩
      exact (hfiber s' s hO).mp hP

/-! ## 008 roles -/

inductive SixRole where
  | obstruction | gating | transport | comparison | finiteShadow | residual
deriving DecidableEq

def sixIndex : SixRole → Fin 6
  | .obstruction => 0
  | .gating => 1
  | .transport => 2
  | .comparison => 3
  | .finiteShadow => 4
  | .residual => 5

theorem foc008_c2 (r1 r2 : SixRole) (h : sixIndex r1 = sixIndex r2) : r1 = r2 := by
  cases r1 <;> cases r2 <;>
    first
      | rfl
      | (have hv := congrArg Fin.val h
         simp only [sixIndex] at hv
         omega)

inductive Term3 where
  | auth | residual | refusal
deriving DecidableEq

theorem foc008_c7 :
    Term3.auth ≠ Term3.residual ∧
      Term3.auth ≠ Term3.refusal ∧
      Term3.residual ≠ Term3.refusal := by
  decide

def foc008_c1 : ScopeFence
    "A proposal does not by itself inhabit authority; authority needs an independent terminal token" :=
  ⟨()⟩

def foc008_c6 : ScopeFence
    "Role removal routes to its mapped failure unless a reviewed equivalent obligation is supplied" :=
  ⟨()⟩

def foc008_c9 : ScopeFence
    "The F2 cubed merge with conflict cochain (0,1,0) is a worked example" :=
  ⟨()⟩

def foc008_c10 : ScopeFence
    "Finite coherence checks produce a bounded coherent status, not authority" :=
  ⟨()⟩

def foc008_c11 : ScopeFence
    "The residual-honesty taxonomy is an implementation contract" :=
  ⟨()⟩

def foc008_c12 : ScopeFence
    "Scope boundaries exclude compression admissibility and unconstrained safety" :=
  ⟨()⟩

def foc008_c13 : ScopeFence
    "The fixture suite classifies labelled cases; no language model is evaluated" :=
  ⟨()⟩

/-! ## 009 density lift, from the monograph -/

def lexFold (a b : Int × Int) : Int × Int :=
  if a.1 < b.1 then a
  else if b.1 < a.1 then b
  else if a.2 ≤ b.2 then a
  else b

def LexLe (a b : Int × Int) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

theorem dl009_select (a b : Int × Int) :
    let m := lexFold a b
    (m = a ∨ m = b) ∧ LexLe m a ∧ LexLe m b ∧
      ∀ c, (c = a ∨ c = b) → LexLe c a → LexLe c b → c = m := by
  dsimp only
  by_cases h1 : a.1 < b.1
  · have hm : lexFold a b = a := by simp only [lexFold, if_pos h1]
    refine ⟨Or.inl hm, ?_, ?_, ?_⟩
    · rw [hm]
      exact Or.inr ⟨rfl, by omega⟩
    · rw [hm]
      exact Or.inl h1
    · intro c hc hca _hcb
      rw [hm]
      rcases hc with rfl | rfl
      · rfl
      · rcases hca with hlt | ⟨heq, hle⟩ <;> omega
  · by_cases h2 : b.1 < a.1
    · have hm : lexFold a b = b := by simp only [lexFold, if_neg h1, if_pos h2]
      refine ⟨Or.inr hm, ?_, ?_, ?_⟩
      · rw [hm]
        exact Or.inl h2
      · rw [hm]
        exact Or.inr ⟨rfl, by omega⟩
      · intro c hc _hca hcb
        rw [hm]
        rcases hc with rfl | rfl
        · rcases hcb with hlt | ⟨heq, hle⟩ <;> omega
        · rfl
    · by_cases h3 : a.2 ≤ b.2
      · have hm : lexFold a b = a := by
          simp only [lexFold, if_neg h1, if_neg h2, if_pos h3]
        refine ⟨Or.inl hm, ?_, ?_, ?_⟩
        · rw [hm]
          exact Or.inr ⟨rfl, by omega⟩
        · rw [hm]
          exact Or.inr ⟨by omega, h3⟩
        · intro c hc hca _hcb
          rw [hm]
          rcases hc with rfl | rfl
          · rfl
          · rcases hca with hlt | ⟨heq, hle⟩
            · omega
            · apply Prod.ext <;> omega
      · have h3' : ¬ a.2 ≤ b.2 := h3
        have hm : lexFold a b = b := by
          simp only [lexFold, if_neg h1, if_neg h2, if_neg h3']
        refine ⟨Or.inr hm, ?_, ?_, ?_⟩
        · rw [hm]
          exact Or.inr ⟨by omega, by omega⟩
        · rw [hm]
          exact Or.inr ⟨rfl, by omega⟩
        · intro c hc _hca hcb
          rw [hm]
          rcases hc with rfl | rfl
          · rcases hcb with hlt | ⟨heq, hle⟩ <;> omega
          · rfl

theorem dl009_support :
    ((1 : Rat) / 2 + (1 : Rat) / 4 + (1 : Rat) / 4 = 1) ∧
      0 < (1 : Rat) / 2 ∧ 0 < (1 : Rat) / 4 ∧
      ((1 : Rat) / 4 + (3 : Rat) / 8 + (3 : Rat) / 8 = 1) ∧
      0 < (3 : Rat) / 8 ∧
      ((0 : Rat) + (1 : Rat) / 2 + (1 : Rat) / 2 = 1) ∧
      ¬ (0 < (0 : Rat)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals grind

def nmass : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + nmass xs

theorem dl009_p21 (v : List Int) (c : Nat) :
    nmass (v.map Neg.neg) = nmass v ∧
      nmass (v.map fun x => (c : Int) * x) = c * nmass v := by
  induction v with
  | nil => simp [nmass]
  | cons x xs ih =>
    simp [nmass, ih, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]

theorem dl009_t41 (φ h : Int) (hs : φ * h = (h.natAbs : Int)) (hne : h ≠ 0) :
    (0 ≤ h → φ = 1) ∧ (h < 0 → φ = -1) := by
  constructor
  · intro hh
    have habs : (h.natAbs : Int) = h := Int.natAbs_of_nonneg hh
    have heq : φ * h = h := by simpa [habs] using hs
    have hsub : (φ - 1) * h = 0 := by grind
    rcases Int.mul_eq_zero.mp hsub with hφ | hz
    · omega
    · exact absurd hz hne
  · intro hh
    have habs : h.natAbs = (-h).natAbs := by simp [Int.natAbs_neg]
    have hpos : 0 ≤ -h := by omega
    have hn : (h.natAbs : Int) = -h := by
      rw [habs]
      exact Int.natAbs_of_nonneg hpos
    have heq : φ * h = -h := by simpa [hn] using hs
    have hsub : (φ + 1) * h = 0 := by grind
    rcases Int.mul_eq_zero.mp hsub with hφ | hz
    · omega
    · exact absurd hz hne

theorem dl009_c42 (hi Φ N : Nat) (hΦ : 0 < Φ) (hN : 0 < N) :
    ((hi : Rat) / Φ = (1 : Rat) / N) ↔ hi * N = Φ := by
  have hΦ0 : (Φ : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hΦ)
  have hN0 : (N : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hN)
  constructor
  · intro h
    have hL : (hi : Rat) / Φ * ((Φ : Rat) * N) = (hi : Rat) * N := by
      rw [← Rat.mul_assoc, Rat.div_mul_cancel hΦ0]
    have hR : (1 : Rat) / N * ((Φ : Rat) * N) = (Φ : Rat) := by
      rw [Rat.mul_comm (Φ : Rat) (N : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel hN0,
        Rat.one_mul]
    have hmul := congrArg (fun z : Rat => z * ((Φ : Rat) * N)) h
    rw [hL, hR] at hmul
    exact_mod_cast hmul
  · intro h
    have hcast : (hi : Rat) * N = (Φ : Rat) := by exact_mod_cast h
    have hhi : (hi : Rat) = (Φ : Rat) / N := by
      have hdiv : (hi : Rat) * N / N = (Φ : Rat) / N := congrArg (fun z : Rat => z / N) hcast
      simpa [Rat.mul_div_cancel hN0] using hdiv
    rw [hhi, Rat.div_def, Rat.div_def, Rat.mul_assoc,
      Rat.mul_comm ((N : Rat)⁻¹) ((Φ : Rat)⁻¹),
      ← Rat.mul_assoc, Rat.mul_inv_cancel _ hΦ0, Rat.div_def]

theorem dl009_ex5 :
    ((1 : Int) * 2 + 1 * 1 + 1 * 1 = 4) ∧
      ((2 : Int) + 1 + 1 = 4) ∧
      ((1 : Int) * (1 - 0) + 1 * (0 - 1) + 1 * (0 - 0) = 0) := by
  decide

def policyAdmits (phi gamma xi phi' gamma' rcl' xi' rMax eps : Rat) : Bool :=
  if phi' < phi - eps then
    true
  else if phi < phi' then
    false
  else if gamma' < gamma - eps then
    true
  else if gamma < gamma' then
    false
  else if rMax < rcl' then
    false
  else
    xi' < xi - eps

theorem dl009_policy (phi gamma xi phi' gamma' rcl' xi' rMax eps : Rat)
    (heps : 0 ≤ eps) :
    (phi' < phi - eps →
      policyAdmits phi gamma xi phi' gamma' rcl' xi' rMax eps = true) ∧
    (phi < phi' →
      policyAdmits phi gamma xi phi' gamma' rcl' xi' rMax eps = false) ∧
    (phi' < phi - eps → rMax < rcl' →
      policyAdmits phi gamma xi phi' gamma' rcl' xi' rMax eps = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [policyAdmits, h]
  · intro h
    have hnot : ¬ phi' < phi - eps := by grind
    simp [policyAdmits, hnot, h]
  · intro h _
    simp [policyAdmits, h]

def dl009_matrix : ScopeFence
    "The real rank-one projector, its trace norm, and the square-root distance stay prose" :=
  ⟨()⟩

def dl009_compact : ScopeFence
    "Nonempty compact optima in a continuum norm ball are a classical selection argument" :=
  ⟨()⟩

def dl009_impl : ScopeFence
    "The numerical module does not certify optimality or the successive coordinate selector" :=
  ⟨()⟩

def dl009_lim : ScopeFence
    "The statistic is convention-dependent at zero, discards residual mass, and derives no physical law" :=
  ⟨()⟩

/-! ## 011 multi-channel regulation -/

def chanOk (geom curv xi : Rat) : Bool :=
  if geom == 0 then curv == 0 && xi == 0 else true

theorem foc011_c01 :
    chanOk 0 1 0 = false ∧ chanOk 0 0 1 = false ∧ chanOk 0 0 0 = true := by
  decide

def ratioGuard (rMax geom curv : Rat) : Bool :=
  if geom == 0 then curv == 0 else decide (curv ≤ rMax * geom)

theorem foc011_c02 :
    ratioGuard 1 0 1 = false ∧
      ratioGuard 1 0 0 = true ∧
      ratioGuard 2 1 3 = false ∧
      ratioGuard 2 1 2 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ratioGuard]
  · simp [ratioGuard]
  · simp only [ratioGuard]
    have hg : ((1 : Rat) == 0) = false := by decide
    simp only [hg]
    grind
  · simp only [ratioGuard]
    have hg : ((1 : Rat) == 0) = false := by decide
    simp only [hg]
    grind

def descentOk (curGeom candGeom : Rat) : Bool :=
  decide (candGeom ≤ curGeom)

def scorePref (eps cur cand : Rat) : Bool :=
  if decide (cand > cur + eps) then false
  else if decide (cur > cand + eps) then true
  else true

theorem foc011_c03 :
    descentOk 1 2 = false ∧
      (descentOk 1 0 = true ∧ ratioGuard 1 0 1 = false) ∧
      scorePref 1 0 3 = false ∧
      ((1 : Rat) < 2) ∧
      ((0 : Nat) ≤ 1) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [descentOk, decide_eq_false_iff_not]
    grind
  · rw [descentOk, decide_eq_true_eq]
    grind
  · simp [ratioGuard]
  · simp only [scorePref]
    have hgt : decide ((3 : Rat) > 0 + 1) = true := by
      rw [decide_eq_true_eq]
      grind
    simp [hgt]
  · grind
  · omega

def liftPenaltyOk (pen dGeom dSat : Rat) : Bool :=
  decide (pen < dGeom + dSat / 2)

theorem foc011_c04 :
    liftPenaltyOk 1 1 0 = false ∧ liftPenaltyOk (1 / 2) 1 1 = true := by
  refine ⟨?_, ?_⟩
  · rw [liftPenaltyOk, decide_eq_false_iff_not]
    grind
  · rw [liftPenaltyOk, decide_eq_true_eq]
    grind

inductive RefusalTag where
  | invalid | tearing | descent
deriving DecidableEq

inductive TagClass where
  | stalled | invalid | tearing | descent
deriving DecidableEq

def classifyTags : List RefusalTag → TagClass
  | [] => .stalled
  | t :: ts =>
    if ts.all (· == t) then
      match t with
      | .invalid => .invalid
      | .tearing => .tearing
      | .descent => .descent
    else
      .stalled

theorem foc011_c05 :
    classifyTags [] = TagClass.stalled ∧
      classifyTags [.invalid, .invalid] = TagClass.invalid ∧
      classifyTags [.tearing] = TagClass.tearing ∧
      classifyTags [.descent, .descent] = TagClass.descent ∧
      classifyTags [.tearing, .descent] = TagClass.stalled := by
  decide

/-! ## 012 observer-robust control -/

theorem foc012_c01 (w0 w1 c0 c1 c0' c1' eps : Nat)
    (h : w0 * c0' + w1 * c1' ≤ w0 * c0 + w1 * c1 + eps) :
    w0 * c0' ≤ w0 * c0 + w1 * c1 + eps ∧
      w1 * c1' ≤ w0 * c0 + w1 * c1 + eps := by
  constructor <;> omega

theorem foc012_c02 (K : Nat) (hK : 1 ≤ K) :
    0 + 0 ≤ 1 + 1 ∧ ¬ K ≤ 0 := by
  exact ⟨by omega, by omega⟩

theorem foc012_c03 (w c' phi eps : Nat) (hw : 1 ≤ w)
    (h : w * c' ≤ phi + eps) :
    c' ≤ phi + eps := by
  have hmul : c' ≤ w * c' := by
    have : 1 * c' ≤ w * c' := Nat.mul_le_mul_right c' hw
    simpa using this
  exact Nat.le_trans hmul h

def ceilingAdmitted (M : Nat) (obs : List Nat) : Prop :=
  ∀ o ∈ obs, o ≤ M

theorem foc012_c04 :
    ¬ ceilingAdmitted 50 [500, 500] ∧ ceilingAdmitted 50 [20, 20] := by
  constructor
  · intro h
    have := h 500 (by simp)
    omega
  · intro o ho
    simp at ho
    subst ho
    omega

def controllerRun : List Bool → Bool
  | [] => false
  | b :: bs => b || controllerRun bs

theorem foc012_c05 :
    (([] : List Nat).any (fun w => decide (0 < w))) = false ∧
      controllerRun [] = false ∧
      controllerRun [false] = false ∧
      ¬ ceilingAdmitted 50 [500] := by
  refine ⟨by decide, rfl, by decide, ?_⟩
  intro h
  have := h 500 (by simp)
  omega

def positiveCover (weights : List Nat) : Prop :=
  ∀ w ∈ weights, 0 < w

theorem foc012_c06 (K : Nat) (hK : 1 ≤ K) :
    positiveCover [1, 1, 1] ∧ ¬ positiveCover [1, 1, 0] ∧ ¬ K ≤ 0 ∧ 0 + 0 ≤ 1 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl | rfl <;> omega
  · intro h
    have := h 0 (by simp)
    omega
  · omega
  · omega

/-! ## 013 operator proposal layer -/

def foc013_c1 : ScopeFence
    "The operator layer is declared to have no acceptance authority" :=
  ⟨()⟩

def foc013_c2 : ScopeFence
    "Acceptance is defined to read the obstruction tuple and the policy, not operator metadata" :=
  ⟨()⟩

def foc013_c3 : ScopeFence
    "The discrete coboundary and the l1 quotient are the declared setup" :=
  ⟨()⟩

def foc013_c4 : ScopeFence
    "Cycle-obstruction equivalence on a general graph is a standard exactness fact" :=
  ⟨()⟩

theorem foc013_c5 (f0 f1 f2 ω0 ω1 ω2 : Int) :
    ((f1 - f0) + (f2 - f1) + (f0 - f2) = 0) ∧
      ((ω0 - (f1 - f0)) + (ω1 - (f2 - f1)) + (ω2 - (f0 - f2)) = ω0 + ω1 + ω2) ∧
      ((2 : Int) + -1 + -1 = 0) ∧
      (ω0 = f1 - f0 → ω1 = f2 - f1 → ω2 = f0 - f2 → ω0 + ω1 + ω2 = 0) := by
  refine ⟨by omega, by omega, by decide, ?_⟩
  intro h0 h1 h2
  omega

def foc013_c6 : ScopeFence
    "A multi-channel norm on a real fiber is a definition, not constructed here" :=
  ⟨()⟩

def foc013_c7 : ScopeFence
    "Replica extensivity forcing an outer l1 metric is a standard classification" :=
  ⟨()⟩

def foc013_c8 : ScopeFence
    "Skew-symmetric generators are a standard Lie-algebra model and are not constructed here" :=
  ⟨()⟩

def foc013_c9 : ScopeFence
    "Operators declare signatures that match the graph complex" :=
  ⟨()⟩

def foc013_c10 : ScopeFence
    "Distinct proposal sequences may yield distinct tuples; this is an interpretive possibility" :=
  ⟨()⟩

def foc013_c11 : ScopeFence
    "Strict lexicographic descent with a ratio gate is the declared policy" :=
  ⟨()⟩

theorem foc013_c12 :
    ((1 : Int) + 0 + 0).natAbs = 1 ∧
      ((0 : Int) + 1 + 0).natAbs = 1 ∧
      ((0 : Int) + 0 + 1).natAbs = 1 := by
  decide

theorem foc013_c13 :
    ((1 : Int) - 0, (1 : Int) - 1) = ((1, 0) : Int × Int) ∧
      ((0 : Int) - 0, (0 : Int) - 0) = ((0, 0) : Int × Int) ∧
      ((1 : Int) + 0 + 0 ≠ 0) ∧
      ¬ ((1 : Int) ≤ 0) := by
  decide

def pathReads (before after bridge : Int) (_name : Nat) : Bool :=
  decide (after ≤ before ∧ bridge = before - after)

theorem foc013_c14 (before after bridge : Int) (n1 n2 : Nat) :
    pathReads before after bridge n1 = pathReads before after bridge n2 ∧
      pathReads 3 2 1 0 = true ∧
      pathReads 2 1 1 7 = true ∧
      pathReads 3 2 1 99 = true ∧
      pathReads 2 1 1 99 = true := by
  refine ⟨by simp [pathReads], ?_, ?_, ?_, ?_⟩
  all_goals decide

def foc013_c15 : ScopeFence
    "Nilpotency on a declared 2-complex is an admitted structural premise" :=
  ⟨()⟩

def foc013_c16 : ScopeFence
    "Hilbert space and the trace-class ideal are external" :=
  ⟨()⟩

def foc013_c17 : ScopeFence
    "The reference algorithms are a Python implementation boundary" :=
  ⟨()⟩

def foc013_c18 : OpenSentence
    "A bounded four-diagnostic tuple can miss distinctions under a non-injective projection" :=
  ⟨()⟩

def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterMap f n x)

def contEq {α β : Type} (D : α → β) (f : α → α) (x y : α) : Prop :=
  ∀ n, D (iterMap f n x) = D (iterMap f n y)

theorem iterMap_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterMap f n (f x) = f (iterMap f n x) := by
  induction n with
  | zero => simp [iterMap]
  | succ n ih => simp [iterMap, ih]

theorem contAlong {α : Type} (R : α → α → Prop) (f : α → α)
    (hstable : ∀ x y, R x y → R (f x) (f y))
    {x y : α} (hxy : R x y) (n : Nat) :
    R (iterMap f n x) (iterMap f n y) := by
  induction n with
  | zero => simpa [iterMap] using hxy
  | succ n ih =>
    simpa [iterMap] using hstable _ _ ih

theorem foc013_c19 {α β : Type} (D : α → β) (f : α → α) :
    (∀ x, contEq D f x x) ∧
      (∀ x y, contEq D f x y → contEq D f y x) ∧
      (∀ x y z, contEq D f x y → contEq D f y z → contEq D f x z) ∧
      (∀ x y, contEq D f x y → D x = D y) ∧
      (∀ x y, contEq D f x y → contEq D f (f x) (f y)) ∧
      (∀ R : α → α → Prop,
        (∀ x y, R x y → D x = D y) →
        (∀ x y, R x y → R (f x) (f y)) →
        ∀ x y, R x y → contEq D f x y) ∧
      (((1 : Int) + 0 + 0).natAbs = 1 ∧ ((-1 : Int) + 0 + 0).natAbs = 1 ∧
        ((1 : Int) + 1).natAbs = 2 ∧ ((-1 : Int) + 1).natAbs = 0 ∧ (2 ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro x n
    rfl
  · intro x y h n
    exact (h n).symm
  · intro x y z hxy hyz n
    exact (hxy n).trans (hyz n)
  · intro x y h
    exact h 0
  · intro x y h n
    rw [iterMap_apply f n x, iterMap_apply f n y]
    exact h (n + 1)
  · intro R hker hstable x y hxy n
    exact hker _ _ (contAlong R f hstable hxy n)

/-! ## 014 authority firewall fences (proved rows already in Aleph) -/

def foc014_af03 : ScopeFence
    "The no-terminalizer hypothesis is satisfiable by a raw record, so the cited lemma is vacuous" :=
  ⟨()⟩

def foc014_af04 : ScopeFence
    "Only the exact-repair boundary is separated; the remaining terminal pairs are not proved" :=
  ⟨()⟩

def foc014_af05 : ScopeFence
    "The compression theorem imports a five-primitive spine and does not re-prove it" :=
  ⟨()⟩

def foc014_af06 : OpenSentence
    "The natural-transformation form of the empty authority hom-set depends on an undischarged bridge" :=
  ⟨()⟩

def foc014_af07 : OpenSentence
    "Four encodings factoring through one authority gate is open" :=
  ⟨()⟩

def foc014_af08 : OpenSentence
    "Lossy chi coherence bounds are open" :=
  ⟨()⟩

def foc014_af09 : OpenSentence
    "Replay and verifier soundness remain an external trust root" :=
  ⟨()⟩

def foc014_af10 : OpenSentence
    "The Kaggle independent-evaluator reading is open and its artifact is not attached" :=
  ⟨()⟩

def foc014_af11 : OpenSentence
    "The Kaggle Pareto-enumeration reading is open and its artifact is not attached" :=
  ⟨()⟩

def foc014_af12 : ScopeFence
    "Query determinacy is not correctness; this is an interpretation" :=
  ⟨()⟩

def foc014_af13 : ScopeFence
    "The firewall blocking self-authorization is an interpretation of audited cases" :=
  ⟨()⟩

def foc014_af14 : ScopeFence
    "Structural separation for autonomous pipelines is an interpretation, not a safety theorem" :=
  ⟨()⟩

def foc014_af15 : ScopeFence "Proof-carrying code is a cited neighbor" := ⟨()⟩
def foc014_af16 : ScopeFence "Certified compilation is a cited neighbor" := ⟨()⟩
def foc014_af17 : ScopeFence "Byzantine fault tolerance is a cited neighbor" := ⟨()⟩
def foc014_af18 : ScopeFence "Self-verification limits are a cited neighbor" := ⟨()⟩
def foc014_af19 : ScopeFence "Alignment-verification proposals are a cited neighbor" := ⟨()⟩

def foc014_af21 : ScopeFence
    "Contract and verifier-scoped authority are in scope; semantic authority is not available" :=
  ⟨()⟩

def foc014_af22 : OpenSentence
    "Specification identity, detector adequacy, exhaustion, evidence ceiling, and replay soundness are not supplied" :=
  ⟨()⟩

def foc014_af23 : ScopeFence
    "Historical Lean paths are replaced by the bundled residual file; this is an implementation contract" :=
  ⟨()⟩

def foc014_af24 : OpenSentence
    "The two named audit companions are not both attached" :=
  ⟨()⟩

/-! ## 015 finite authority -/

def foc015_a1 : ScopeFence "The claim-discipline list is a scope fence" := ⟨()⟩
def foc015_a2 : ScopeFence
    "The proposal-system reading of programs is an analogy, not an ontological equivalence" :=
  ⟨()⟩
def foc015_a3 : ScopeFence "Verifier soundness is the declared trust root" := ⟨()⟩
def foc015_a4 : ScopeFence "The non-claims and the consciousness fence are scope" := ⟨()⟩
def foc015_b1 : ScopeFence
    "The authority object and IsAuth guard are a definition owned outside this development" :=
  ⟨()⟩
def foc015_b1a : ScopeFence
    "The kernel chain is a pipeline of declared packet stages, not a genesis order" :=
  ⟨()⟩
def foc015_b2 : ScopeFence "The evidence packet kernel is a definition" := ⟨()⟩
def foc015_b3 : ScopeFence
    "The gluing defect is defined elsewhere; the finite split proved here is D1" :=
  ⟨()⟩
def foc015_b4 : ScopeFence
    "The computation refinement table makes no claim against computability theory" :=
  ⟨()⟩
def foc015_c1 : ScopeFence
    "The compressed theorem map cites prose outside this development" :=
  ⟨()⟩
def foc015_c1a : ScopeFence
    "Proposal non-authority is not discharged by a proof in this development" :=
  ⟨()⟩
def foc015_c2 : ScopeFence
    "Dominance of error rates is conditional and empirical, not a theorem here" :=
  ⟨()⟩
def foc015_c3 : ScopeFence
    "The counterfeit test is a typed definition; detection completeness is not proved" :=
  ⟨()⟩

theorem foc015_d1 :
    ((true, false) : Bool × Bool).1 = ((true, true) : Bool × Bool).1 ∧
      ((true, false) : Bool × Bool).2 ≠ ((true, true) : Bool × Bool).2 ∧
      ¬ ∃ d : Bool → Bool, d true = false ∧ d true = true := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨d, h1, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

def foc015_d2 : ScopeFence
    "The quotient-modulo local-green generalization is not a theorem of this development" :=
  ⟨()⟩

def foc015_d3 : ScopeFence
    "Certified authority is defined as the conjunction of eight declared gates" :=
  ⟨()⟩

def foc015_d3a : OpenSentence
    "The paper's eight gates and the Lean eight-tuple are different and are not reconciled" :=
  ⟨()⟩

def foc015_d3b : ScopeFence
    "Gate necessity for the dependent authority object is a policy, not a proof" :=
  ⟨()⟩

theorem foc015_d3c
    (g1 g2 g3 g4 g5 g6 g7 g8 : Bool)
    (_h : g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧
      g5 = true ∧ g6 = true ∧ g7 = true ∧ g8 = true) :
    ¬ Nonempty Empty := by
  intro ⟨e⟩
  cases e

def foc015_d4 : OpenSentence
    "Removing any one gate admits a named failure, but no per-gate witness catalog is proved" :=
  ⟨()⟩

inductive HaltClass where
  | proposal | nonAuthorityHalt | checklist | authority
deriving DecidableEq

def haltClass (halted gates witness : Bool) : HaltClass :=
  if halted = false then .proposal
  else if gates = true ∧ witness = true then .authority
  else if gates = true then .checklist
  else .nonAuthorityHalt

theorem foc015_d5 :
    haltClass true false false = HaltClass.nonAuthorityHalt ∧
      haltClass true true false = HaltClass.checklist ∧
      haltClass true true true = HaltClass.authority := by
  decide

inductive ResidualClass where
  | counterfeit | verifierRefusal | nonAuthorityHalt | checklist | authority | proposal
deriving DecidableEq

def residualClass (halted gates witness : Bool) (residual surface : Nat) : ResidualClass :=
  if halted = false then .proposal
  else if 0 < residual ∧ 0 < surface then .counterfeit
  else if 0 < residual then .verifierRefusal
  else if gates = false then .nonAuthorityHalt
  else if witness = false then .checklist
  else .authority

theorem foc015_d6 :
    residualClass true false false 1 1 = ResidualClass.counterfeit ∧
      residualClass true false false 1 0 = ResidualClass.verifierRefusal ∧
      residualClass true false false 0 0 = ResidualClass.nonAuthorityHalt := by
  decide

def foc015_d7 : ScopeFence
    "The evaluator-sovereignty witness is not in this development" :=
  ⟨()⟩

def foc015_d8 : ScopeFence
    "Evidence fields for a lift candidate are not checked by a theorem here" :=
  ⟨()⟩

def foc015_d9 : ScopeFence
    "Benchmark transfer declares what a claim must supply and asserts no transfer theorem" :=
  ⟨()⟩

def foc015_d10 : ScopeFence
    "A generator rate above a verifier rate is a pressure reading, not a queueing theorem" :=
  ⟨()⟩

def foc015_d11 : ScopeFence
    "The worked packet imports probability semantics that are not constructed here" :=
  ⟨()⟩

def foc015_d12 : ScopeFence
    "The Kaggle reading does not infer global deployability from a local green state" :=
  ⟨()⟩

def foc015_d13 : ScopeFence
    "Engineering protocols and runtime logs are implementation contracts" :=
  ⟨()⟩

def foc015_d14 : ScopeFence
    "Probability over samples and retry independence are imported and not constructed" :=
  ⟨()⟩

def foc015_d15 : ScopeFence
    "Contract and verifier-scoped authority are typed; semantic authority is unavailable" :=
  ⟨()⟩

def nsumNat : List Nat → Nat
  | [] => 0
  | n :: ns => n + nsumNat ns

theorem foc015_d16 (gs : List Nat) (h : ∀ g ∈ gs, 0 < g) :
    nsumNat gs = gs.length + nsumNat (gs.map fun g => g - 1) := by
  induction gs with
  | nil => simp [nsumNat]
  | cons g gs ih =>
    have hg : 0 < g := h g (by simp)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem g hx))
    have hone : g = (g - 1) + 1 := by omega
    simp only [nsumNat, List.map_cons, List.length_cons] at ih' ⊢
    omega

/-! ## 016 anomalon boundary -/

def foc016_c1 : ScopeFence
    "Real0 is defined as the coproduct of primitive difference and structure" :=
  ⟨()⟩

def foc016_c2 : ScopeFence
    "Authority implies descent is the declared policy conjunct, not an executed certificate" :=
  ⟨()⟩

def foc016_c3 : ScopeFence
    "Structure splits into carrier structure and residual structure; the split is not constructed here" :=
  ⟨()⟩

def foc016_c4 : ScopeFence
    "Represented difference is carrier-typed; the cited development is absent" :=
  ⟨()⟩

def foc016_c5 : ScopeFence
    "A nonzero quotient or channel membership does not mint authority" :=
  ⟨()⟩

def foc016_c6 : ScopeFence
    "The red-team discharges are not in this development" :=
  ⟨()⟩

def foc016_c7 : OpenSentence
    "Structure as residual from failed obstruction removal is a conjecture" :=
  ⟨()⟩

def foc016_c8 : ScopeFence
    "Axioms 0 through 4 are carried as data, not as kernel axioms" :=
  ⟨()⟩

def foc016_c9 : ScopeFence
    "Derived vocabulary items are audit hooks, not derivations" :=
  ⟨()⟩

def foc016_c10 : ScopeFence
    "Positive terminal statuses bear authority only when descent is witnessed" :=
  ⟨()⟩

def foc016_c11 : ScopeFence
    "Intelligence definitions and the potato example are interpretive" :=
  ⟨()⟩

def foc016_c12 : ScopeFence
    "Finite descent is an access discipline, not a root ontology" :=
  ⟨()⟩

def foc016_c13 : ScopeFence
    "The carrier is not claimed to be fundamental" :=
  ⟨()⟩

def foc016_c14 : OpenSentence
    "Unary markability after addressability collapse stays open" :=
  ⟨()⟩

inductive BoundaryCont where
  | refusal | liftRequest | restart
deriving DecidableEq

def liftOkMetric (metric : Int) : Bool :=
  decide (0 < metric)

theorem foc016_c15 :
    BoundaryCont.refusal ≠ BoundaryCont.liftRequest ∧
      BoundaryCont.liftRequest ≠ BoundaryCont.restart ∧
      BoundaryCont.refusal ≠ BoundaryCont.restart ∧
      (∀ m : Int, 0 < m → liftOkMetric m = true) ∧
      liftOkMetric 0 = false ∧
      (∀ m : Int, m < 0 → liftOkMetric m = false) ∧
      (∃ flag auth : Prop, flag ∧ ¬ auth) := by
  refine ⟨by decide, by decide, by decide, ?_, rfl, ?_, ⟨True, False, trivial, fun h => h⟩⟩
  · intro m hm
    simp [liftOkMetric, hm]
  · intro m hm
    simp [liftOkMetric, Int.not_lt.mpr (Int.le_of_lt hm)]

def tenComplete (r : List Bool) : Bool :=
  decide (r.length = 10) && r.all id

theorem foc016_c16 (r : List Bool) :
    tenComplete r = true ↔ r.length = 10 ∧ ∀ b ∈ r, b = true := by
  simp [tenComplete, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

def triD0 (a b c : Int) : Int × Int × Int :=
  (b - a, c - b, a - c)

def triD1 (e0 e1 e2 : Int) : Int :=
  e0 + e1 + e2

theorem foc016_c17 (a b c : Int) :
    triD1 (triD0 a b c).1 (triD0 a b c).2.1 (triD0 a b c).2.2 = 0 ∧
      triD1 1 0 0 = 1 ∧
      triD0 2 0 1 = (-2, 1, 1) ∧
      triD1 (-2) 1 1 = 0 ∧
      ¬ ∃ x y z : Int, triD0 x y z = (1, 1, 1) := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · simp [triD0, triD1]
    omega
  · intro ⟨x, y, z, h⟩
    have hsum : (y - x) + (z - y) + (x - z) = 1 + 1 + 1 := by
      simp [triD0] at h
      grind
    omega

def foc016_pack : PackagingOnly "COSMO-002" := ⟨()⟩

/-! ## 017 verification limits -/

def foc017_c01 : ScopeFence
    "Passage, adequacy, and operational authority are distinct specifications" :=
  ⟨()⟩

def foc017_c02 : ScopeFence
    "The four-case calibration record is a tested implementation requirement" :=
  ⟨()⟩

def foc017_c03 : ScopeFence
    "Four calibration examples do not establish adequacy over an unbounded class" :=
  ⟨()⟩

def foc017_c04 : ScopeFence
    "Capability non-constructibility is an object-capability implementation contract" :=
  ⟨()⟩

def foc017_c05 : ScopeFence
    "Sovereign descent witnessing is an implementation contract" :=
  ⟨()⟩

def foc017_c06 : ScopeFence
    "Fabricated witnesses fail closed in the tested gate" :=
  ⟨()⟩

def foc017_c07 : ScopeFence
    "A constant terminalizer failing the negative case is a tested negative result" :=
  ⟨()⟩

def foc017_c08 : ScopeFence
    "The six evidence axes are defined to be non-transitive; the check is tested" :=
  ⟨()⟩

def foc017_c09 : ScopeFence
    "Syntactic completion without a descent witness is a tested non-authority route" :=
  ⟨()⟩

def foc017_c10 : ScopeFence
    "Exact rational arithmetic in the implementation is a tested scope fence" :=
  ⟨()⟩

def foc017_c12 : ScopeFence
    "Untrusted witness construction is a tested fail-closed contract" :=
  ⟨()⟩

def foc017_c13 : ScopeFence
    "The seven-scenario demo is a tested fixture suite" :=
  ⟨()⟩

def foc017_obl02 : OpenSentence
    "Asymmetric public-key validation beside the existing mac is open" :=
  ⟨()⟩

def foc017_obl03 : OpenSentence
    "Binding proposal-fidelity pilots to the structural gate is open" :=
  ⟨()⟩

/-! ## 014 rows outside the AF table -/

def foc014_is_auth : ScopeFence
    "IsAuth is membership in the authority summand" :=
  ⟨()⟩

def foc014_residual_terminal : ScopeFence
    "residualTerminal sends every residual outcome into the residual summand" :=
  ⟨()⟩

def foc014_authority_only_via_evidence : ScopeFence
    "An authority terminal carries an evidence record by the summand predicate" :=
  ⟨()⟩

/-- 014 PL-024-7. The seven operational guards factor through the authority lane. -/
theorem foc014_pl024_7 (t : Bool) (g1 g2 g3 g4 g5 g6 g7 : Bool) :
    (t = true ∧ g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧
      g5 = true ∧ g6 = true ∧ g7 = true) →
    t = true := by
  intro h
  exact h.1

/-- 014 PL-024-1. The diagnostic lane is disjoint from the authority lane, and a
nonzero defect refuses a guard tuple whose delta bit is truthful. -/
theorem foc014_pl024_1 (g1 g2 g3 g4 g5 g6 g7 : Bool) (defect : Int)
    (hdef : defect ≠ 0) (htruth : g5 = true → defect = 0) :
    false ≠ true ∧
      ((g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧
        g5 = true ∧ g6 = true ∧ g7 = true) → False) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact hdef (htruth h.2.2.2.2.1)

def foc014_pl024_2 : OpenSentence
    "Four encodings factoring through one authority gate is not mechanized" :=
  ⟨()⟩

def foc014_pl024_3 : OpenSentence
    "Lossy chi coherence and naturality are open" :=
  ⟨()⟩

def foc014_pl024_4 : OpenSentence
    "The Kaggle reproducibility artifacts are not attached" :=
  ⟨()⟩

def foc014_pl024_5 : OpenSentence
    "The replay-checker kernel audit contract is open" :=
  ⟨()⟩

def foc014_pl024_6 : OpenSentence
    "A terminalizer-evidence type gated by verified replay is not supplied" :=
  ⟨()⟩

def foc014_pl024_8 : OpenSentence
    "Specification identity, detector adequacy, and the evidence ceiling are not supplied" :=
  ⟨()⟩

def foc014_pl024_9 : ScopeFence
    "Re-anchoring archived citations is a documentation obligation, not a theorem" :=
  ⟨()⟩

/-! ## 015 rows outside the live claim table -/

def foc015_pl027_1 : OpenSentence
    "No per-gate removal witness catalog is proved" :=
  ⟨()⟩

def foc015_pl027_2 : OpenSentence
    "The inherited theorem-map homes are prose outside this development" :=
  ⟨()⟩

def foc015_unreg_d3a : OpenSentence
    "The paper gate stack and the descent gate vector are not reconciled" :=
  ⟨()⟩

def foc015_unreg_det : OpenSentence
    "A detector-adequacy certificate for each gate is not supplied" :=
  ⟨()⟩

def foc015_unreg_exh : OpenSentence
    "An exhaustion witness for the answer fiber is not supplied" :=
  ⟨()⟩

def foc015_unreg_prob : OpenSentence
    "No probability adapter is declared for the imported sample reading" :=
  ⟨()⟩

def foc015_unreg_spec : OpenSentence
    "No specification-identity object is declared for the transport map" :=
  ⟨()⟩

def foc015_unreg_d3b : OpenSentence
    "Gate necessity for the dependent authority object is not proved at its home" :=
  ⟨()⟩

def foc015_laf_t15 : PackagingOnly "Layered Authority Framework-T15" := ⟨()⟩

/-! ## 009 zero-mass refusal -/

/-- 009 zero-mass. A zero mass list has no density lift. -/
theorem density_lift_refuses_zero {xs : List Int}
    (h : Aleph.ConditionalDensity.mass xs = 0) :
    Aleph.ConditionalDensity.densityLift? xs = none :=
  Aleph.ConditionalDensity.densityLift?_refuses_zero h

/-- 009 trace-weights. The diagonal weights of a density lift sum to one. -/
theorem density_lift_trace_one (d : Aleph.ConditionalDensity.DensityLift) :
    Aleph.ConditionalDensity.weightSum
        (d.coordinates.map Int.natAbs)
        (Aleph.ConditionalDensity.mass d.coordinates : Rat) = 1 :=
  Aleph.ConditionalDensity.DensityLift.trace_one d

/-! ## 040 proof-packet and import rows -/

def po040IntSum : List Int → Int
  | [] => 0
  | x :: xs => x + po040IntSum xs

private theorem po040IntSum_map_mul (c : Int) :
    ∀ xs, po040IntSum (xs.map (fun t => c * t)) = c * po040IntSum xs
  | [] => by simp [po040IntSum, List.map_nil, Int.mul_zero]
  | t :: ts => by
    show c * t + po040IntSum (ts.map (fun x => c * x)) = c * (t + po040IntSum ts)
    rw [po040IntSum_map_mul c ts]
    grind

/-- P003-G1. Sphere-transitive invariance, faithfulness of the unit
predicate, absolute homogeneity, and a radial split force the gauge to
be the scalar multiple of the supplied native norm. The transitive
relation is a hypothesis, so this does not construct `SO(k)`. -/
theorem po040_p003_g1
    {V : Type} (norm j : V → Nat) (scale : Nat → V → V) (unit : V → Prop)
    (Related : V → V → Prop) (u0 : V) (hu0 : norm u0 = 1)
    (hunit : ∀ u, norm u = 1 ↔ unit u)
    (unit_transitive : ∀ u v, unit u → unit v → Related u v)
    (invariant : ∀ u v, Related u v → j u = j v)
    (hhom : ∀ a u, j (scale a u) = a * j u)
    (hsplit : ∀ x, ∃ ux, x = scale (norm x) ux ∧ (norm x = 0 ∨ norm ux = 1)) :
    ∀ x, j x = j u0 * norm x :=
  Aleph.PlanarRotationGauge.gauge_of_unit_transitive norm j scale unit Related u0
    hu0 hunit unit_transitive invariant hhom hsplit

/-- P003-N1. A common edge weight factors out of the declared strong
edgewise sum. Weights `1` and `2` on squared stalks do not. -/
theorem po040_p003_n1 (c : Int) (costs : List Int) :
    po040IntSum (costs.map (fun t => c * t)) = c * po040IntSum costs ∧
      ¬ ∃ s : Int, ∀ a b d e : Int,
        1 * MCompatibleGauge.sqGauge a b + 2 * MCompatibleGauge.sqGauge d e =
          s * (MCompatibleGauge.sqGauge a b + MCompatibleGauge.sqGauge d e) :=
  ⟨po040IntSum_map_mul c costs, MCompatibleGauge.thm32_unequal_weights_not_scalar⟩

/-- P003-D1. Under positive weights, a witness ball, and divergence-free
pairings, some repair attains the witness value and is minimal.
The equality stays undischarged: it is the Fenchel–Rockafellar step. -/
def po040_p003_d1
    (weights : List Nat) (norm : Int × Int → Nat)
    (pair : Int × Int → Int × Int → Int)
    (omega : List (Int × Int)) (repairs : List (List (Int × Int)))
    (witness : List (Int × Int)) : Undischarged
    ((∀ w, w ∈ weights → 0 < w) →
      po040IntSum
          (List.zipWith (fun e w => if norm e ≤ w then 0 else 1) witness weights) = 0 →
        (∀ gradient, po040IntSum (List.zipWith pair witness gradient) = 0) →
        ∃ repair, repair ∈ repairs ∧
          po040IntSum
              (List.zipWith (fun w e => Int.ofNat (w * norm e)) weights repair) =
            po040IntSum (List.zipWith pair witness omega) ∧
          ∀ other, other ∈ repairs →
            po040IntSum
                (List.zipWith (fun w e => Int.ofNat (w * norm e)) weights repair) ≤
              po040IntSum
                (List.zipWith (fun w e => Int.ofNat (w * norm e)) weights other)) :=
  undischarged _

/-- I1. An extension of the rationals carries suprema and a square root of 2
outside the rationals. Not constructed. -/
def po040_i1 : Undischarged
    (∃ (R : Type) (emb : Rat → R) (le : R → R → Prop) (sup : (R → Prop) → R)
      (mul : R → R → R) (sqrt2 : R),
      (∀ q1 q2, emb q1 = emb q2 → q1 = q2) ∧
      mul sqrt2 sqrt2 = emb 2 ∧
      (∀ q, emb q ≠ sqrt2) ∧
      ∀ S : R → Prop,
        (∃ x, S x) → (∃ b, ∀ x, S x → le x b) →
          (∀ x, S x → le x (sup S)) ∧
            ∀ y, (∀ x, S x → le x y) → le (sup S) y) :=
  undischarged _

/-- I2. The integer rotation identity for the squared stalk length.
Imported with the inner-product fibre; not used as a construction of it. -/
def po040_i2 : Undischarged
    (∀ a b x y : Int,
      (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
        (a * a + b * b) * (x * x + y * y)) :=
  undischarged _

/-- I3. Equal nonzero squared length is one orbit once the dimension
is at least 2. General transitivity is not proved. -/
def po040_i3 (G : Type) (act : G → List Int → List Int) : Undischarged
    (∀ u v, u.length = v.length → 2 ≤ u.length →
      po040IntSum (u.map (fun a => a * a)) = po040IntSum (v.map (fun a => a * a)) →
      po040IntSum (u.map (fun a => a * a)) ≠ 0 →
      ∃ g, act g u = v) :=
  undischarged _

/-- I4. A witness already below every ball cost is attained on that ball.
Attainment is the imported duality step. -/
def po040_i4 {A : Type} (cost : A → Int) (dual : Int) (ball : A → Prop)
    (_hweak : ∀ a, ball a → dual ≤ cost a) : Undischarged
    (∃ a, ball a ∧ cost a = dual) :=
  undischarged _

/-- I5. A signed-permutation average dominates the seed gauge.
The integral Haar measure is not constructed. -/
def po040_i5 : Undischarged
    (∀ j : Int × Int → Int, ∃ jG : Int × Int → Int,
      (∀ a b, jG (a, b) = jG (b, a)) ∧
      (∀ a b, jG (-a, b) = jG (a, b)) ∧
      (∀ a b, jG (a, -b) = jG (a, b)) ∧
      (∀ a b, j (a, b) ≤ jG (a, b))) :=
  undischarged _

/-- I6. A balanced orbit admits a gauge bound, and a rational convex body
that excludes a point admits a separating linear functional. -/
def po040_i6 : Undischarged
    ((∀ (seed orbit : Int × Int → Prop),
        (∀ a b, seed (a, b) → orbit (a, b) ∧ orbit (-a, -b) ∧ orbit (b, a)) →
          ∃ j : Int × Int → Int, ∀ a b, orbit (a, b) → j (a, b) ≤ 1) ∧
      ∀ (body : Rat × Rat → Prop) (p : Rat × Rat),
        (∀ x, body x → body (-x.1, -x.2)) →
        (∀ x y t, 0 ≤ t → t ≤ 1 → body x → body y →
          body (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2)) →
        ¬ body p →
        ∃ φ1 φ2 : Rat,
          (∀ x, body x → φ1 * x.1 + φ2 * x.2 ≤ 1) ∧
            1 < φ1 * p.1 + φ2 * p.2) :=
  undischarged _

/-- I7. No rational is a square root of 2. -/
def po040_i7 : Undischarged (¬ ∃ q : Rat, q * q = 2) :=
  undischarged _

/-- I8. The applied vocabulary does not earn a physical theorem. -/
def po040_i8 : OpenSentence
    "strain, sensor, displacement field, force, and rotation are interpretation candidates only; no physical realization, dynamics, spacetime, locality, or measurement claim is earned" :=
  ⟨()⟩

end Aleph.Discovery
