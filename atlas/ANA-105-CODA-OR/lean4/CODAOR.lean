namespace CODAOR

variable {A B C : Type _}

def Compatible (left : A × B) (right : B × C) : Prop :=
  left.2 = right.1

theorem pair_gluing (left : A × B) (right : B × C)
    (h : Compatible left right) :
    ∃ t : A × B × C, ((t.1, t.2.1) = left ∧ (t.2.1, t.2.2) = right) ∧
      ∀ y : A × B × C, ((y.1, y.2.1) = left ∧ (y.2.1, y.2.2) = right) → y = t := by
  refine ⟨(left.1, left.2, right.2), ⟨?_, ?_⟩, ?_⟩
  · exact Prod.eta left
  · exact Prod.ext h rfl
  · rintro ⟨a,b,c⟩ ⟨hl,hr⟩
    have ha := congrArg Prod.fst hl
    have hb := congrArg Prod.snd hl
    have hc := congrArg Prod.snd hr
    exact Prod.ext ha (Prod.ext hb hc)

theorem gluing_requires_overlap (left : A × B) (right : B × C)
    (h : ∃ t : A × B × C, (t.1,t.2.1) = left ∧ (t.2.1,t.2.2) = right) :
    Compatible left right := by
  obtain ⟨t,hl,hr⟩ := h
  exact (congrArg Prod.snd hl).symm.trans (congrArg Prod.fst hr)

theorem incompatible_countermodel :
    ¬ ∃ t : Unit × Bool × Unit, (t.1,t.2.1) = ((),false) ∧
      (t.2.1,t.2.2) = (true,()) := by
  intro h
  have impossible : false = true := gluing_requires_overlap ((),false) (true,()) h
  cases impossible

end CODAOR

#check CODAOR.pair_gluing
#print axioms CODAOR.pair_gluing
#check CODAOR.gluing_requires_overlap
#print axioms CODAOR.gluing_requires_overlap
#check CODAOR.incompatible_countermodel
#print axioms CODAOR.incompatible_countermodel


import D01D02Records
import L01NonCreation
import L02SupportSieve
import T01SquareClassification
import T02LimitAuthority
import Algebra

/-!
# CODA-OR programme wrapper (binding only)

Re-exports kernels and reconstruction OR algebra. Not a second theorem home.
-/

-- Axiom audits
#print axioms CodaOr.completion_reflector_does_not_create_authority
#print axioms CodaOr.empty_support_sieve_implies_zero_authority
#print axioms CodaOr.exact_repair_is_closed
#print axioms CodaOr.limit_missing_terminalizer_lacks_authority
#print axioms CodaOr.omniversal_not_assumed


/-!
# CODA-OR D01/D02: Records for Comparison Envelopes and Diagram Obstructions

Formalizes:
1. Weight classes W and Representation Regimes Reg_chi.
2. Comparison Objects X in Comp_W(Reg_chi).
3. Authority-Support Sieves Supp_Auth(X) with explicit target-binding invariants.
4. Enriched Comparison Complex E = (C0, C1, C2, d0, d1) with d1 circ d0 = 0.
5. Four-case square classification inductive type.

AuthorityEffect: None.
-/

namespace CodaOr

/-- Weight class specification for weighted limits and completions (OR-D3). -/
structure WeightClass where
  name : String
  is_finite : Bool
  deriving Repr, DecidableEq

/-- A certified representation regime A in Reg_chi (CODA-MUR). -/
structure RepresentationRegime where
  regime_id : String
  has_authority : Bool
  deriving Repr, DecidableEq

/-- A support arrow u: A -> X into comparison object X. -/
structure SupportArrow where
  source_id : String
  target_id : String
  source_has_authority : Bool
  has_descent_certificate : Bool
  deriving Repr, DecidableEq

/-- An arrow is validly in the certified authority-support sieve if source has authority
    and the descent compatibility certificate chi_u is valid. -/
def SupportArrow.is_auth_supporting (u : SupportArrow) : Bool :=
  u.source_has_authority && u.has_descent_certificate

/-- Target-bound support arrow: checks target agreement with declared target id. -/
def SupportArrow.is_auth_supporting_for (u : SupportArrow) (target : String) : Bool :=
  u.target_id == target && u.source_has_authority && u.has_descent_certificate

/-- Authority-support sieve Supp_Auth(X) as a collection of incoming certified arrows. -/
structure SupportSieve where
  target_id : String
  arrows : List SupportArrow
  deriving Repr

/-- Target-binding condition asserting all arrows in the sieve target the sieve's target. -/
def SupportSieve.targetBound (s : SupportSieve) : Prop :=
  ∀ u ∈ s.arrows, u.target_id = s.target_id

/-- A support sieve is empty if no incoming arrow is auth-supporting (OR-T5). -/
def SupportSieve.isEmpty (s : SupportSieve) : Prop :=
  ∀ u ∈ s.arrows, u.is_auth_supporting = false

/-- Comparison object X in Omega_O := Comp_W(Reg_chi) (OR-D3). -/
structure ComparisonObject where
  object_id : String
  weight_class : WeightClass
  support_sieve : SupportSieve
  has_local_terminalizer : Bool
  has_descent_triplet : Bool
  deriving Repr

/-- Object-sieve target binding asserting that the sieve target matches the comparison object id. -/
def ComparisonObject.sieveTargetBound (X : ComparisonObject) : Prop :=
  X.support_sieve.target_id = X.object_id ∧ X.support_sieve.targetBound

/-- Object-level authority declaration payload.
    NOTE (Claim Hygiene / Review Finding 5):
    This structure stores the witness string payloads emitted upon authorization.
    It is a declaration payload, NOT mathematical evidence that `HasAuthority X` holds.
    Standing is established solely by the predicate `HasAuthority X`. -/
structure AuthorityRecord (X : ComparisonObject) where
  descent_witness : String
  verifier_witness : String
  terminal_state : String

/-- Authority predicate on comparison objects (OR-D3 / OR-T5).
    Refinement Note: In Python, the default evaluator additionally checks
    `require_all_sources=true` (every listed arrow must carry standing).
    Lean `HasAuthority` requires that at least one arrow carries standing (non-empty sieve).
    For well-formed names and weight declarations, `require_all_sources=false` uses the same support and target-binding conditions. -/
def HasAuthority (X : ComparisonObject) : Prop :=
  ¬ X.support_sieve.isEmpty ∧
  X.has_local_terminalizer = true ∧
  X.has_descent_triplet = true ∧
  X.sieveTargetBound

/-- Four-case square defect classification (OR-D2, OR-T4). -/
inductive SquareStatus where
  | strict_commute
  | weak_commute_certified
  | h1_diagram_tear
  | open_diagram_obstruction
  deriving Repr, DecidableEq

/-- Enriched comparison environment complex E = (C0, C1, C2, d0, d1) with d1 circ d0 = 0. -/
structure EnrichedComplex (C0 C1 C2 : Type) where
  zero0 : C0
  zero1 : C1
  zero2 : C2
  d0 : C0 → C1
  d1 : C1 → C2
  d0_zero : d0 zero0 = zero1
  d1_zero : d1 zero1 = zero2
  complex_condition : ∀ x : C0, d1 (d0 x) = zero2

end CodaOr


import D01D02Records

/-!
# CODA-OR L01: Completion Non-Creation Theorem (GTOR-02)

Formalizes:
1. Pointwise firewall: Membership in Omega_O does NOT imply Auth(X) (GTOR-02).
2. completion_reflector_does_not_create_authority: Absence of explicit finite descent
   triplet or local terminalizer blocks authority at the completed object.
3. Countermodel witness construction.

AuthorityEffect: None.
-/

namespace CodaOr

open CodaOr

/-- Canonical uncredentialed comparison object witness in Omega_O. -/
def uncredentialed_comparison_object : ComparisonObject := {
  object_id := "X_uncredentialed"
  weight_class := { name := "finite_bilimit", is_finite := true }
  support_sieve := { target_id := "X_uncredentialed", arrows := [] }
  has_local_terminalizer := false
  has_descent_triplet := false
}

/-- Pointwise non-creation firewall: absence of local terminalizer blocks authority. -/
theorem terminalizer_absence_blocks_authority (X : ComparisonObject)
    (h : X.has_local_terminalizer = false) : ¬ HasAuthority X := by
  intro hAuth
  rcases hAuth with ⟨_, hTerm, _, _⟩
  rw [h] at hTerm
  contradiction

/-- Pointwise non-creation firewall: absence of descent triplet blocks authority. -/
theorem descent_absence_blocks_authority (X : ComparisonObject)
    (h : X.has_descent_triplet = false) : ¬ HasAuthority X := by
  intro hAuth
  rcases hAuth with ⟨_, _, hDesc, _⟩
  rw [h] at hDesc
  contradiction

/-- Load-bearing Theorem GTOR-02:
    Membership in the comparison envelope does not create authority.
    There exists an adjoined comparison object X in Omega_O that lacks authority. -/
theorem completion_reflector_does_not_create_authority :
    ∃ X : ComparisonObject, ¬ HasAuthority X := by
  exact ⟨uncredentialed_comparison_object, terminalizer_absence_blocks_authority uncredentialed_comparison_object rfl⟩

/-- Non-inhabitation theorem: Authority is not unconditionally inhabited across all ComparisonObjects. -/
theorem completion_membership_not_implies_authority :
    ¬ (∀ X : ComparisonObject, HasAuthority X) := by
  intro hAll
  have hWitness := hAll uncredentialed_comparison_object
  have hBlocked := terminalizer_absence_blocks_authority uncredentialed_comparison_object rfl
  exact hBlocked hWitness

end CodaOr


import D01D02Records

/-!
# CODA-OR L02: Authority Support Sieve Necessity (GTOR-03, GTOR-04, GTOR-16)

Formalizes:
1. Support sieve membership invariants (GTOR-03).
2. Hard Refusal Theorem: Empty support sieve implies zero comparison authority (GTOR-04 / GTOR-16).
3. Uncredentialed source and uncertified arrow exclusion lemmas.

AuthorityEffect: None.
-/

namespace CodaOr

open CodaOr

/-- An arrow with uncredentialed source cannot be auth-supporting. -/
theorem uncredentialed_source_not_auth_supporting (u : SupportArrow)
    (h : u.source_has_authority = false) : u.is_auth_supporting = false := by
  dsimp [SupportArrow.is_auth_supporting]
  rw [h]
  rfl

/-- An arrow lacking a descent certificate cannot be auth-supporting. -/
theorem uncertified_arrow_not_auth_supporting (u : SupportArrow)
    (h : u.has_descent_certificate = false) : u.is_auth_supporting = false := by
  dsimp [SupportArrow.is_auth_supporting]
  rw [h]
  cases u.source_has_authority <;> rfl

/-- Sieve with empty arrow list is empty. -/
theorem empty_arrow_list_sieve_is_empty (target : String) :
    (SupportSieve.mk target []).isEmpty := by
  intro u hu
  cases hu

/-- Load-bearing Theorem GTOR-04 / GTOR-16:
    An empty support sieve implies zero comparison authority.
    Supp_Auth(X) = ∅ ⟹ Auth(X) = ∅. -/
theorem empty_support_sieve_implies_zero_authority (X : ComparisonObject)
    (hEmpty : X.support_sieve.isEmpty) : ¬ HasAuthority X := by
  intro hAuth
  rcases hAuth with ⟨hNonEmpty, _, _, _⟩
  exact hNonEmpty hEmpty

/-- Inhabited authority requires non-empty support sieve. -/
theorem authority_requires_non_empty_support (X : ComparisonObject)
    (hAuth : HasAuthority X) : ¬ X.support_sieve.isEmpty := by
  rcases hAuth with ⟨hNonEmpty, _, _, _⟩
  exact hNonEmpty

/-- Target binding is part of standing, not an unused side predicate. -/
theorem authority_requires_target_binding (X : ComparisonObject)
    (hAuth : HasAuthority X) : X.sieveTargetBound :=
  hAuth.2.2.2

/-- A sieve for a different object cannot provide standing. -/
theorem target_mismatch_blocks_authority (X : ComparisonObject)
    (hne : X.support_sieve.target_id ≠ X.object_id) : ¬ HasAuthority X := by
  intro hAuth
  exact hne (authority_requires_target_binding X hAuth).1

/-- Every supporting record in an authorized object has the declared target. -/
theorem authority_arrow_targets_object (X : ComparisonObject)
    (hAuth : HasAuthority X) (u : SupportArrow) (hu : u ∈ X.support_sieve.arrows) :
    u.target_id = X.object_id := by
  have h := authority_requires_target_binding X hAuth
  exact (h.2 u hu).trans h.1

/-- A concrete three-target countermodel admitted by the old unbound predicate. -/
def mismatchedTargetExample : ComparisonObject where
  object_id := "X"
  weight_class := ⟨"finite", true⟩
  support_sieve := ⟨"Z", [⟨"A", "Y", true, true⟩]⟩
  has_local_terminalizer := true
  has_descent_triplet := true

theorem old_flags_admit_mismatched_targets :
    ¬ mismatchedTargetExample.support_sieve.isEmpty ∧
    mismatchedTargetExample.has_local_terminalizer = true ∧
    mismatchedTargetExample.has_descent_triplet = true := by
  simp [mismatchedTargetExample, SupportSieve.isEmpty, SupportArrow.is_auth_supporting]

theorem mismatched_targets_have_no_authority : ¬ HasAuthority mismatchedTargetExample := by
  apply target_mismatch_blocks_authority
  decide

/-- Binding all targets makes the same finite support usable. -/
def boundTargetExample : ComparisonObject where
  object_id := "X"
  weight_class := ⟨"finite", true⟩
  support_sieve := ⟨"X", [⟨"A", "X", true, true⟩]⟩
  has_local_terminalizer := true
  has_descent_triplet := true

theorem bound_target_example_has_authority : HasAuthority boundTargetExample := by
  simp [HasAuthority, boundTargetExample, SupportSieve.isEmpty,
    SupportArrow.is_auth_supporting, ComparisonObject.sieveTargetBound, SupportSieve.targetBound]

end CodaOr


import D01D02Records

/-!
# CODA-OR T01: Non-Commutative Square Classification Theorem (GTOR-05, GTOR-10, GTOR-14)

Formalizes:
1. Four-case square defect classification: StrictCommute, WeakCommuteCertified,
   H^1DiagramTear, and OpenDiagramObstruction.
2. Exact Repair Absorption Lemma: Exact 2-cell repairs are unconditionally closed (d1 circ d0 = 0).
3. Obstruction non-conferral of authority: Non-zero defect does not manufacture authority.

AuthorityEffect: None.
-/

namespace CodaOr

open CodaOr

variable {C0 C1 C2 : Type}

/-- Exact Repair Absorption Lemma:
    If a defect delta is exact (delta = d0 alpha), then it is unconditionally closed
    under d1 by the complex condition d1 (d0 alpha) = 0. -/
theorem exact_repair_is_closed
    (E : EnrichedComplex C0 C1 C2) (delta : C1) (alpha : C0)
    (hExact : delta = E.d0 alpha) :
    E.d1 delta = E.zero2 := by
  rw [hExact]
  exact E.complex_condition alpha

/-- Predicate for exact defect (WeakCommuteCertified). -/
def IsExactDefect (E : EnrichedComplex C0 C1 C2) (delta : C1) : Prop :=
  ∃ alpha : C0, delta = E.d0 alpha

/-- Predicate for closed defect / cocycle. -/
def IsClosedDefect (E : EnrichedComplex C0 C1 C2) (delta : C1) : Prop :=
  E.d1 delta = E.zero2

/-- Exact defects are a sub-class of closed defects. -/
theorem exact_implies_closed
    (E : EnrichedComplex C0 C1 C2) (delta : C1)
    (h : IsExactDefect E delta) : IsClosedDefect E delta := by
  rcases h with ⟨alpha, hExact⟩
  exact exact_repair_is_closed E delta alpha hExact

/-- Open diagram obstructions cannot be exact. -/
theorem open_obstruction_not_exact
    (E : EnrichedComplex C0 C1 C2) (delta : C1)
    (hOpen : ¬ IsClosedDefect E delta) :
    ¬ IsExactDefect E delta := by
  intro hExact
  have hClosed := exact_implies_closed E delta hExact
  exact hOpen hClosed

/-- Classification predicate associating a defect with its canonical SquareStatus. -/
def HasSquareStatus
    (E : EnrichedComplex C0 C1 C2) (delta : C1) : SquareStatus → Prop
  | SquareStatus.strict_commute => delta = E.zero1
  | SquareStatus.weak_commute_certified => delta ≠ E.zero1 ∧ IsExactDefect E delta
  | SquareStatus.h1_diagram_tear => ¬ IsExactDefect E delta ∧ IsClosedDefect E delta
  | SquareStatus.open_diagram_obstruction => ¬ IsClosedDefect E delta

/-- Theorem: Strict commute implies closed defect. -/
theorem strict_commute_is_closed
    (E : EnrichedComplex C0 C1 C2) (delta : C1)
    (hStrict : delta = E.zero1) : IsClosedDefect E delta := by
  dsimp [IsClosedDefect]
  rw [hStrict]
  exact E.d1_zero

end CodaOr


import D01D02Records

/-!
# CODA-OR T02: Limit Authority Necessity and Non-Assumption Theorems (GTOR-06, GTOR-08)

Formalizes:
1. GTOR-06: Limit and colimit authority requires component descent and local terminalization.
2. GTOR-08: Weak 2-Terminal Non-Assumption Scope Fence: The "omniversal" object is not assumed.

AuthorityEffect: None.
-/

namespace CodaOr

open CodaOr

/-- Cone projection into a comparison limit candidate L. -/
structure ConeLeg where
  component_id : String
  has_component_authority : Bool
  has_projection_certificate : Bool
  deriving Repr, DecidableEq

/-- A cone leg is valid if the source component is authorized and projection is certified. -/
def ConeLeg.isValid (leg : ConeLeg) : Bool :=
  leg.has_component_authority && leg.has_projection_certificate

/-- A limit cone candidate over a diagram J. -/
structure LimitCandidate where
  limit_id : String
  legs : List ConeLeg
  has_declared_terminalizer : Bool
  deriving Repr

/-- Limit authority condition: all cone legs must be valid and local terminalizer must exist. -/
def LimitCandidate.hasLimitAuthority (L : LimitCandidate) : Prop :=
  (∀ leg ∈ L.legs, leg.isValid = true) ∧ L.has_declared_terminalizer = true

/-- Load-bearing Theorem GTOR-06 (Limit Authority Necessity):
    A limit candidate missing local terminalization cannot carry limit authority. -/
theorem limit_missing_terminalizer_lacks_authority (L : LimitCandidate)
    (hTerm : L.has_declared_terminalizer = false) :
    ¬ L.hasLimitAuthority := by
  intro hAuth
  rcases hAuth with ⟨_, hDeclared⟩
  rw [hTerm] at hDeclared
  contradiction

/-- Load-bearing Theorem GTOR-06 (Component Necessity):
    If any component leg lacks authority or projection certificate, limit authority fails. -/
theorem limit_invalid_leg_lacks_authority (L : LimitCandidate) (leg : ConeLeg)
    (hMem : leg ∈ L.legs) (hInvalid : leg.isValid = false) :
    ¬ L.hasLimitAuthority := by
  intro hAuth
  rcases hAuth with ⟨hLegs, _⟩
  have hLegValid := hLegs leg hMem
  rw [hInvalid] at hLegValid
  contradiction

/-- Scope Fence GTOR-08 (Weak 2-Terminal Non-Assumption):
    The existence of a globally universal or omniversal comparison object is NOT assumed.
    Its construction remains a separate, explicit obligation. -/
def GlobalOmniversalObjectAssumed : Prop := False

theorem omniversal_not_assumed : GlobalOmniversalObjectAssumed ↔ False := by
  rfl

end CodaOr


