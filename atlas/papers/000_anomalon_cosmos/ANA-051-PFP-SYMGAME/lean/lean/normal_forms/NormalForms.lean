/-!
  Single-File Constructive Normal Forms Formalization (`NormalForms.lean`)
  ========================================================================
  Standalone Lean 4 formalization (zero Mathlib, zero `Classical.choice`, zero `sorry`,
  zero `admit`, zero floating-point approximations) unifying:
    1. Core Constructive Finite-Set Toolkit & Exact Rational Arithmetic (`ExactRat`)
    2. Meta-Schema, 16 Canonical Terminals, Naming Rule (`nf.<domain>.<form>`),
       Four-Pillar Quadrilateral & Type-Level Authority Firewall (`AuthorityEffect.None`)
    3. Classical Relational Spectrum (all 14):
         0NF, 1NF, 2NF, 3NF (Codd <-> Zaniolo), EKNF, BCNF, 4NF, ETNF, RFNF, SKNF,
         5NF, 6NF, DKNF, and NF2 (Schek-Scholl Partitioned Normal Form)
    4. Bridge & Operational SQL (2):
         WIR-Relvar Bridge, SQL-TOTAL
    5. Change, Cochain, Hodge, Topology & Agent-State Cohomology (9):
         BQNF (incl. all 6 extremum/quantile theorems + exact additive CDC recomputation
         agreement), BQNF-FSP, GBQNF, MSSN-BQNF (pinned K0 nilpotence), RATIONAL_QUOTIENT,
         SIGN_SWITCHING (F2 XOR group), DHNF (constructive Hodge orthogonality & uniqueness),
         TSNF (simplicial boundary nilpotence & Euler-Poincare), ASCNF
    6. FSP & Physics (7):
         BSS-NF (Cycle Holonomy Obstruction Theorem), MIC-NF (4-axiom Meron Involution
         Cancellation & Strict Positivity Theorem), BQNF-FSIGN (change & physics v1.3),
         RBNF, BQNF-REGGE, CDT-FSIGN-NF
    7. CODA, PFP, Compilation, Representation & Runtime (10):
         PFNF, EQNF (4-point claim hygiene + universal quotient factorization uniqueness),
         CODA-MUR, CpNF, TBNF (exact 38-char alphabet), DBCNF, MSSNF (Stage -1 radical void
         + split retraction), ZFNF, ASRF (and deprecated alias ACNF)
    8. DDC Operational Normal Forms (8-rune alphabet + all 8 contracts):
         HCNF, TMNF, CBNF, LLNF, RRNF, TPNF, LNLF, DWNF
    9. Derivation & Ontology (11):
         PDNF, APNF, OBNF, AONF, RPNF, SCNF, IGNF, IRNF, LSNF, SERNF, AINF
   10. Epistemic, Security, Evidence, Motion, Logic & Experimental (30):
         ANF, CNF, EFNF (Endogenous Fidelity & Security Envelope), ENF, FNF, LNF,
         NAR-NF, ObsNF, ODNF, ONF, PvNF, RNF, SnNF, StNF, CDCEF, CertF, DDANF, LLF,
         ProvF, QANF, FCNF, HENF, LRBNF, 7NF, BellCNF, XGauge, GAUGE, QCNF, QONF
   11. Symbol Game `LlmTurnPayloadV1` (`omega.symbol-game.llm-turn.v1`),
         6-Slot BQNF Prompt Compiler & Fail-Closed Cybernetic Immune Gate
   12. SQL Candidate Coverage Exhaustiveness (`nf_candidate_coverage`), Classical SQL
         0NF->6NF Schema Progression Witnesses, Shell2 vs Fill2, and BQNF CDC Cache Repair
   13. Complete Contract Registry (92 contracts) & `#print axioms` Audit

  AuthorityEffect: None (`certified_implies_authorized = false` enforced by type).
-/

namespace NormalForms

/-! ============================================================================
    SECTION 1: CONSTRUCTIVE FINITE SET, EXACT RATIONAL & ALGEBRAIC TOOLKIT
    ============================================================================ -/

def memP {α : Type} (a : α) : List α → Prop
  | [] => False
  | x :: xs => a = x ∨ memP a xs

def memB {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs =>
    match decEq a x with
    | isTrue _ => true
    | isFalse _ => memB a xs

theorem memB_eq_true_iff {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, memB a xs = true ↔ memP a xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  | x :: xs => by
    unfold memB memP
    cases decEq a x with
    | isTrue h =>
      exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
    | isFalse h =>
      constructor
      · intro hm
        exact Or.inr ((memB_eq_true_iff a xs).mp hm)
      · intro hp
        cases hp with
        | inl heq => exact False.elim (h heq)
        | inr hmem => exact (memB_eq_true_iff a xs).mpr hmem

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | true => allB p xs
    | false => false

theorem allB_eq_true_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, allB p xs = true ↔ ∀ x, memP x xs → p x = true
  | [] => ⟨fun _ _ h => False.elim h, fun _ => rfl⟩
  | x :: xs => by
    unfold allB
    cases hx : p x with
    | true =>
      constructor
      · intro hall y hy
        cases hy with
        | inl heq => rw [heq]; exact hx
        | inr hmem => exact (allB_eq_true_iff p xs).mp hall y hmem
      · intro hall
        exact (allB_eq_true_iff p xs).mpr (fun y hy => hall y (Or.inr hy))
    | false =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro hall
        have hxt : p x = true := hall x (Or.inl rfl)
        rw [hx] at hxt
        exact Bool.noConfusion hxt

def anyB {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
    match p x with
    | true => true
    | false => anyB p xs

theorem anyB_eq_true_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, anyB p xs = true ↔ ∃ x, memP x xs ∧ p x = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => False.elim h⟩
  | x :: xs => by
    unfold anyB
    cases hx : p x with
    | true =>
      constructor
      · intro _; exact ⟨x, Or.inl rfl, hx⟩
      · intro _; rfl
    | false =>
      constructor
      · intro hany
        match (anyB_eq_true_iff p xs).mp hany with
        | ⟨y, hy, hpy⟩ => exact ⟨y, Or.inr hy, hpy⟩
      · intro ⟨y, hy, hpy⟩
        cases hy with
        | inl heq =>
          rw [heq] at hpy
          rw [hx] at hpy
          exact Bool.noConfusion hpy
        | inr hmem =>
          exact (anyB_eq_true_iff p xs).mpr ⟨y, hmem, hpy⟩

def subsetP {α : Type} (xs ys : List α) : Prop :=
  ∀ a, memP a xs → memP a ys

def subsetB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  allB (fun a => memB a ys) xs

theorem subsetB_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    subsetB xs ys = true ↔ subsetP xs ys := by
  unfold subsetB subsetP
  constructor
  · intro h a ha
    exact (memB_eq_true_iff a ys).mp ((allB_eq_true_iff (fun x => memB x ys) xs).mp h a ha)
  · intro h
    exact (allB_eq_true_iff (fun x => memB x ys) xs).mpr
      (fun a ha => (memB_eq_true_iff a ys).mpr (h a ha))

theorem subsetP_refl {α : Type} (xs : List α) : subsetP xs xs :=
  fun _ h => h

theorem subsetP_trans {α : Type} {xs ys zs : List α}
    (h1 : subsetP xs ys) (h2 : subsetP ys zs) : subsetP xs zs :=
  fun a ha => h2 a (h1 a ha)

def properSubsetP {α : Type} (xs ys : List α) : Prop :=
  subsetP xs ys ∧ ¬ subsetP ys xs

def properSubsetB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  match subsetB xs ys with
  | true =>
    match subsetB ys xs with
    | true => false
    | false => true
  | false => false

theorem properSubsetB_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    properSubsetB xs ys = true ↔ properSubsetP xs ys := by
  unfold properSubsetB properSubsetP
  cases h1 : subsetB xs ys with
  | false =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro ⟨hsub, _⟩
      have ht := (subsetB_eq_true_iff xs ys).mpr hsub
      rw [h1] at ht
      exact Bool.noConfusion ht
  | true =>
    cases h2 : subsetB ys xs with
    | true =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro ⟨_, hns⟩
        exact False.elim (hns ((subsetB_eq_true_iff ys xs).mp h2))
    | false =>
      constructor
      · intro _
        refine ⟨(subsetB_eq_true_iff xs ys).mp h1, fun hsub => ?_⟩
        have ht := (subsetB_eq_true_iff ys xs).mpr hsub
        rw [h2] at ht
        exact Bool.noConfusion ht
      · intro _; rfl

theorem exists_not_mem_of_not_subsetP {α : Type} [DecidableEq α] :
    ∀ (ys zs : List α), ¬ subsetP ys zs → ∃ y, memP y ys ∧ ¬ memP y zs
  | [], _, h => False.elim (h (fun _ ha => False.elim ha))
  | y :: ys, zs, h =>
    match hmem : memB y zs with
    | true =>
      have hy : memP y zs := (memB_eq_true_iff y zs).mp hmem
      have hrest : ¬ subsetP ys zs := fun hsub =>
        h (fun a ha =>
          match ha with
          | Or.inl heq => heq ▸ hy
          | Or.inr hmem' => hsub a hmem')
      match exists_not_mem_of_not_subsetP ys zs hrest with
      | ⟨w, hw1, hw2⟩ => ⟨w, Or.inr hw1, hw2⟩
    | false =>
      ⟨y, Or.inl rfl, fun hy =>
        Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff y zs).mpr hy))⟩

theorem memP_append {α : Type} (a : α) :
    ∀ (xs ys : List α), memP a (xs ++ ys) ↔ memP a xs ∨ memP a ys
  | [], ys => ⟨fun h => Or.inr h, fun h => h.elim False.elim id⟩
  | x :: xs, ys => by
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr hmem =>
        cases (memP_append a xs ys).mp hmem with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_append a xs ys).mpr (Or.inl hmem))
      | inr h2 =>
        exact Or.inr ((memP_append a xs ys).mpr (Or.inr h2))

def diffL {α : Type} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
    match memB x ys with
    | true => diffL xs ys
    | false => x :: diffL xs ys

theorem memP_diffL {α : Type} [DecidableEq α] (a : α) :
    ∀ (xs ys : List α), memP a (diffL xs ys) ↔ memP a xs ∧ ¬ memP a ys
  | [], _ => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | x :: xs, ys => by
    unfold diffL
    cases hxy : memB x ys with
    | true =>
      have hx : memP x ys := (memB_eq_true_iff x ys).mp hxy
      constructor
      · intro h
        match (memP_diffL a xs ys).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq =>
          rw [heq] at h2
          exact False.elim (h2 hx)
        | inr hmem => exact (memP_diffL a xs ys).mpr ⟨hmem, h2⟩
    | false =>
      have hnx : ¬ memP x ys := fun h =>
        Bool.noConfusion (hxy.symm.trans ((memB_eq_true_iff x ys).mpr h))
      constructor
      · intro h
        cases h with
        | inl heq =>
          rw [heq]
          exact ⟨Or.inl rfl, hnx⟩
        | inr hmem =>
          match (memP_diffL a xs ys).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_diffL a xs ys).mpr ⟨hmem, h2⟩)

def removeElem {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys =>
    match decEq x y with
    | isTrue _ => removeElem x ys
    | isFalse _ => y :: removeElem x ys

theorem memP_removeElem {α : Type} [DecidableEq α] (a x : α) :
    ∀ xs : List α, memP a (removeElem x xs) ↔ memP a xs ∧ a ≠ x
  | [] => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | y :: ys => by
    unfold removeElem
    cases decEq x y with
    | isTrue hxy =>
      constructor
      · intro h
        match (memP_removeElem a x ys).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hay =>
          rw [hxy] at h2
          exact False.elim (h2 hay)
        | inr hmem => exact (memP_removeElem a x ys).mpr ⟨hmem, h2⟩
    | isFalse hxy =>
      constructor
      · intro h
        cases h with
        | inl hay =>
          exact ⟨Or.inl hay, fun hax => hxy (hax.symm.trans hay)⟩
        | inr hmem =>
          match (memP_removeElem a x ys).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hay => exact Or.inl hay
        | inr hmem => exact Or.inr ((memP_removeElem a x ys).mpr ⟨hmem, h2⟩)

theorem removeElem_subset {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    subsetP (removeElem x xs) xs :=
  fun a ha => ((memP_removeElem a x xs).mp ha).1

theorem removeElem_mono {α : Type} [DecidableEq α] (x : α) {xs ys : List α}
    (hsub : subsetP xs ys) : subsetP (removeElem x xs) (removeElem x ys) := by
  intro a ha
  match (memP_removeElem a x xs).mp ha with
  | ⟨hmem, hne⟩ => exact (memP_removeElem a x ys).mpr ⟨hsub a hmem, hne⟩

def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: filterL p xs
    | false => filterL p xs

theorem memP_filterL {α : Type} (p : α → Bool) (a : α) :
    ∀ xs : List α, memP a (filterL p xs) ↔ memP a xs ∧ p a = true
  | [] => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | x :: xs => by
    unfold filterL
    cases hpx : p x with
    | true =>
      constructor
      · intro h
        cases h with
        | inl heq => rw [heq]; exact ⟨Or.inl rfl, hpx⟩
        | inr hmem =>
          match (memP_filterL p a xs).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_filterL p a xs).mpr ⟨hmem, h2⟩)
    | false =>
      constructor
      · intro h
        match (memP_filterL p a xs).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq =>
          rw [heq] at h2
          rw [hpx] at h2
          exact Bool.noConfusion h2
        | inr hmem => exact (memP_filterL p a xs).mpr ⟨hmem, h2⟩

def unionAll {α : Type} : List (List α) → List α
  | [] => []
  | xs :: rest => xs ++ unionAll rest

theorem memP_unionAll {α : Type} (a : α) :
    ∀ xss : List (List α), memP a (unionAll xss) ↔ ∃ xs, memP xs xss ∧ memP a xs
  | [] => ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => False.elim h⟩
  | xs :: rest => by
    unfold unionAll
    constructor
    · intro h
      cases (memP_append a xs (unionAll rest)).mp h with
      | inl hxs => exact ⟨xs, Or.inl rfl, hxs⟩
      | inr hrest =>
        match (memP_unionAll a rest).mp hrest with
        | ⟨ys, hys, hay⟩ => exact ⟨ys, Or.inr hys, hay⟩
    · intro ⟨ys, hys, hay⟩
      cases hys with
      | inl heq =>
        rw [heq] at hay
        exact (memP_append a xs (unionAll rest)).mpr (Or.inl hay)
      | inr hmem =>
        exact (memP_append a xs (unionAll rest)).mpr
          (Or.inr ((memP_unionAll a rest).mpr ⟨ys, hmem, hay⟩))

def pairwiseDistinctB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(memB x xs) && pairwiseDistinctB xs

/-- Exact rational arithmetic without floating-point approximations or Mathlib. -/
structure ExactRat where
  num : Int
  den : Nat
  denPos : 0 < den
  deriving Repr

def ExactRat.zero : ExactRat := ⟨0, 1, by omega⟩
def ExactRat.one : ExactRat := ⟨1, 1, by omega⟩
def ExactRat.ofInt (z : Int) : ExactRat := ⟨z, 1, by omega⟩

def ExactRat.equiv (p q : ExactRat) : Prop :=
  p.num * Int.ofNat q.den = q.num * Int.ofNat p.den

def ExactRat.equivB (p q : ExactRat) : Bool :=
  decide (p.num * Int.ofNat q.den = q.num * Int.ofNat p.den)

def ExactRat.le (p q : ExactRat) : Prop :=
  p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den

def ExactRat.leB (p q : ExactRat) : Bool :=
  decide (p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den)

def ExactRat.add (p q : ExactRat) : ExactRat :=
  ⟨p.num * Int.ofNat q.den + q.num * Int.ofNat p.den,
   p.den * q.den,
   Nat.mul_pos p.denPos q.denPos⟩

def ExactRat.neg (p : ExactRat) : ExactRat :=
  ⟨-p.num, p.den, p.denPos⟩

def ExactRat.sub (p q : ExactRat) : ExactRat :=
  ExactRat.add p (ExactRat.neg q)

def ExactRat.abs (p : ExactRat) : ExactRat :=
  ⟨Int.ofNat p.num.natAbs, p.den, p.denPos⟩

def ExactRat.l1Norm : List ExactRat → ExactRat
  | [] => ExactRat.zero
  | x :: xs => ExactRat.add (ExactRat.abs x) (ExactRat.l1Norm xs)

theorem ExactRat.equiv_refl (p : ExactRat) : ExactRat.equiv p p := rfl

theorem ExactRat.equiv_symm {p q : ExactRat} (h : ExactRat.equiv p q) : ExactRat.equiv q p :=
  h.symm

theorem ExactRat.equiv_trans {p q r : ExactRat}
    (h1 : ExactRat.equiv p q) (h2 : ExactRat.equiv q r) : ExactRat.equiv p r := by
  unfold ExactRat.equiv at *
  have hqd : Int.ofNat q.den ≠ 0 := by
    have := q.denPos
    omega
  have hmul : (p.num * Int.ofNat r.den) * Int.ofNat q.den =
              (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
    calc
      (p.num * Int.ofNat r.den) * Int.ofNat q.den
          = (p.num * Int.ofNat q.den) * Int.ofNat r.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den) (Int.ofNat q.den), ← Int.mul_assoc]
      _   = (q.num * Int.ofNat p.den) * Int.ofNat r.den := by rw [h1]
      _   = (q.num * Int.ofNat r.den) * Int.ofNat p.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat r.den), ← Int.mul_assoc]
      _   = (r.num * Int.ofNat q.den) * Int.ofNat p.den := by rw [h2]
      _   = (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hqd hmul


/-! ============================================================================
    SECTION 2: META-SCHEMA, 16 CANONICAL TERMINALS, QUADRILATERAL & AUTHORITY FENCE
    ============================================================================ -/

/-- Closed 16-member canonical terminal vocabulary (`standard.yaml`). -/
inductive CanonicalTerminal where
  | Preserve
  | Repair
  | Invalidate
  | Recompute
  | Serialize
  | Lift
  | Escalate
  | Unsupported
  | ClosureFailure
  | BudgetUnknown
  | ConservativeInvalidate
  | Quarantine
  | Decompose
  | Refuse
  | Reject
  | Abstain
  deriving DecidableEq, Repr

/-- Type-level governance firewall: certification never mints authority. -/
inductive AuthorityEffect where
  | None
  deriving DecidableEq, Repr

inductive ContractKind where
  | normal_form_contract
  | genesis_contract
  | bridge_contract
  | form_contract
  | transformation_contract
  | authority_contract
  | evidence_contract
  deriving DecidableEq, Repr

inductive TheoryStatus where
  | established | proposed | experimental | admitted
  deriving DecidableEq, Repr

inductive ContractStatus where
  | draft | active | deprecated
  deriving DecidableEq, Repr

inductive VerificationStatus where
  | absent | executable | machine_checked
  deriving DecidableEq, Repr

inductive DataPosture where
  | at_rest | in_motion | in_transformation
  deriving DecidableEq, Repr

inductive MathPosture where
  | operational | formal_algebraic | verified_mechanized
  deriving DecidableEq, Repr

inductive HierarchyLevel where
  | genesis_form | bridge_form | form | normal_form
  | certified_normal_form | authorized_normal_form
  | transformation_contract | authority_contract
  deriving DecidableEq, Repr

inductive ContractFamily where
  | genesis | bridge | shape | change | evidence | epistemic | motion
  | relativistic | representation | transport | compilation | authority
  | experimental | derivation | topology | physics | recursion | query
  | runtime | security | coda | protocol
  deriving DecidableEq, Repr

structure Quadrilateral where
  qualifiesAsTrueNormalForm : Bool
  qualifiesAsExtendedForm : Bool
  schemaDecidable : Bool
  deriving DecidableEq, Repr

/-- Version-independent 3-part naming stem (`naming_rule.yaml`: `nf.<domain>.<form>`). -/
structure ContractStem where
  kindTok : List Char := ['n', 'f']
  domainTok : List Char
  formTok : List Char
  deriving DecidableEq, Repr

def validStem (s : ContractStem) : Bool :=
  decide (s.kindTok = ['n', 'f']) &&
  !(s.domainTok.isEmpty) && !(memB '.' s.domainTok) &&
  !(s.formTok.isEmpty) && !(memB '.' s.formTok)

structure ContractMeta where
  stem : ContractStem
  id : String
  shortName : String
  name : String
  family : ContractFamily
  kind : ContractKind
  level : HierarchyLevel
  dataPosture : DataPosture
  mathPosture : MathPosture
  theoryStatus : TheoryStatus
  contractStatus : ContractStatus
  verificationStatus : VerificationStatus
  quadrilateral : Quadrilateral
  authorityEffect : AuthorityEffect := .None
  certifiedImpliesAuthorized : Bool := false
  deriving DecidableEq, Repr

/-- Type-level Authority Firewall: every contract carries `AuthorityEffect.None`. -/
theorem authority_firewall (m : ContractMeta) : m.authorityEffect = AuthorityEffect.None := by
  cases m.authorityEffect
  rfl


/-! ============================================================================
    SECTION 3: CLASSICAL 0NF (`nf.classical.0nf`)
    ============================================================================ -/

inductive Route0NF where
  | AcceptRawCarrier
  | RejectUnparseableCarrier
  | RequireRelationalDeclaration
  deriving DecidableEq, Repr

def Route0NF.toCanonical : Route0NF → CanonicalTerminal
  | .AcceptRawCarrier => .Preserve
  | .RejectUnparseableCarrier => .Reject
  | .RequireRelationalDeclaration => .Refuse

structure ParseRule (Carrier Val : Type) where
  parse : Carrier → Option (List Val)

def Is0NF {Carrier Val : Type} (rule : ParseRule Carrier Val) (raw : Carrier) : Prop :=
  ∃ vals : List Val, rule.parse raw = some vals

def is_0nf_compliant {Carrier Val : Type} (rule : ParseRule Carrier Val) (raw : Carrier) : Bool :=
  match rule.parse raw with
  | some _ => true
  | none => false

def route0NF {Carrier Val : Type}
    (rule : ParseRule Carrier Val) (raw : Carrier) (claimsRelation : Bool) : Route0NF :=
  match claimsRelation with
  | true => .RequireRelationalDeclaration
  | false =>
    match rule.parse raw with
    | some _ => .AcceptRawCarrier
    | none => .RejectUnparseableCarrier

theorem route0NF_sound {Carrier Val : Type}
    (rule : ParseRule Carrier Val) (raw : Carrier) :
    route0NF rule raw false = .AcceptRawCarrier ↔ Is0NF rule raw := by
  unfold route0NF Is0NF
  cases hp : rule.parse raw with
  | none =>
    constructor
    · intro h; exact Route0NF.noConfusion h
    · intro ⟨_, h⟩; exact Option.noConfusion h
  | some vals =>
    exact ⟨fun _ => ⟨vals, rfl⟩, fun _ => rfl⟩


/-! ============================================================================
    SECTION 4: RELATIONAL SEMANTICS, HEATH (1971) & FAGIN (1977)
    ============================================================================ -/

abbrev Tuple (Attr Val : Type) := Attr → Val
abbrev Relation (Attr Val : Type) := List (Tuple Attr Val)

def agreeOn {Attr Val : Type} (xs : List Attr) (t1 t2 : Tuple Attr Val) : Prop :=
  ∀ a, memP a xs → t1 a = t2 a

def agreeOnB {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) : Bool :=
  allB (fun a => match decEq (t1 a) (t2 a) with | isTrue _ => true | isFalse _ => false) xs

theorem agreeOnB_eq_true_iff {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) :
    agreeOnB xs t1 t2 = true ↔ agreeOn xs t1 t2 := by
  unfold agreeOnB agreeOn
  constructor
  · intro h a ha
    have h1 := (allB_eq_true_iff _ xs).mp h a ha
    cases hdec : decEq (t1 a) (t2 a) with
    | isTrue heq => exact heq
    | isFalse _ => rw [hdec] at h1; exact Bool.noConfusion h1
  · intro h
    apply (allB_eq_true_iff _ xs).mpr
    intro a ha
    cases decEq (t1 a) (t2 a) with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne (h a ha))

def glue {Attr Val : Type} [DecidableEq Attr]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) : Tuple Attr Val :=
  fun a =>
    match memB a xs with
    | true => t1 a
    | false => t2 a

inductive DomainKind where
  | scalar
  | relationValued
  | repeatingGroup
  deriving DecidableEq, Repr

structure DomainDecl (Val : Type) where
  kind : DomainKind
  admits : Val → Prop

structure FD (Attr : Type) where
  lhs : List Attr
  rhs : List Attr
  deriving DecidableEq, Repr

structure SingleFD (Attr : Type) where
  lhs : List Attr
  rhs : Attr
  deriving DecidableEq, Repr

structure MVD (Attr : Type) where
  lhs : List Attr
  rhs : List Attr
  deriving DecidableEq, Repr

structure JD (Attr : Type) where
  comps : List (List Attr)
  deriving DecidableEq, Repr

def satisfiesFD {Attr Val : Type} (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 → agreeOn Y t1 t2

def satisfiesFDB {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (r : Relation Attr Val) (X Y : List Attr) : Bool :=
  allB (fun t1 => allB (fun t2 =>
    match agreeOnB X t1 t2 with
    | true => agreeOnB Y t1 t2
    | false => true) r) r

theorem satisfiesFDB_sound {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (r : Relation Attr Val) (X Y : List Attr) :
    satisfiesFDB r X Y = true → satisfiesFD r X Y := by
  intro h t1 t2 ht1 ht2 hX
  have h1 := (allB_eq_true_iff _ r).mp h t1 ht1
  have h2 := (allB_eq_true_iff _ r).mp h1 t2 ht2
  have hXb : agreeOnB X t1 t2 = true := (agreeOnB_eq_true_iff X t1 t2).mpr hX
  rw [hXb] at h2
  exact (agreeOnB_eq_true_iff Y t1 t2).mp h2

theorem fd_set_invariant {Attr Val : Type} (r1 r2 : Relation Attr Val) (X Y : List Attr)
    (heq : ∀ t, memP t r1 ↔ memP t r2) :
    satisfiesFD r1 X Y ↔ satisfiesFD r2 X Y := by
  constructor
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mpr ht1) ((heq t2).mpr ht2) hX
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mp ht1) ((heq t2).mp ht2) hX

def satisfiesMVD {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 →
    ∃ t3, memP t3 r ∧
      agreeOn X t3 t1 ∧
      agreeOn Y t3 t1 ∧
      agreeOn (diffL H (X ++ Y)) t3 t2

def inProjJoin {Attr Val : Type}
    (r : Relation Attr Val) (comps : List (List Attr)) (t : Tuple Attr Val) : Prop :=
  ∀ R, memP R comps → ∃ t', memP t' r ∧ agreeOn R t t'

def satisfiesJD {Attr Val : Type}
    (H : List Attr) (r : Relation Attr Val) (comps : List (List Attr)) : Prop :=
  ∀ t : Tuple Attr Val, inProjJoin r comps t → ∃ t', memP t' r ∧ agreeOn H t t'

theorem fd_implies_mvd {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr)
    (hfd : satisfiesFD r X Y) : satisfiesMVD H r X Y := by
  intro t1 t2 ht1 ht2 hX
  have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
  refine ⟨t2, ht2, ?_, ?_, fun _ _ => rfl⟩
  · intro a ha; exact (hX a ha).symm
  · intro a ha; exact (hY a ha).symm

/-- **Heath's Theorem (1971)**. -/
theorem heath_lossless_join {Attr Val : Type}
    (H X Y Z : List Attr) (r : Relation Attr Val)
    (hcover : subsetP H (X ++ Y ++ Z))
    (hfd : satisfiesFD r X Y) :
    satisfiesJD H r [X ++ Y, X ++ Z] := by
  intro t hjoin
  match hjoin (X ++ Y) (Or.inl rfl), hjoin (X ++ Z) (Or.inr (Or.inl rfl)) with
  | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
    have hX : agreeOn X t1 t2 := by
      intro a ha
      have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
      have h2 := hag2 a ((memP_append a X Z).mpr (Or.inl ha))
      exact h1.symm.trans h2
    have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
    refine ⟨t2, ht2, ?_⟩
    intro a haH
    have hcov := hcover a haH
    cases (memP_append a (X ++ Y) Z).mp hcov with
    | inl hXY =>
      cases (memP_append a X Y).mp hXY with
      | inl haX => exact hag2 a ((memP_append a X Z).mpr (Or.inl haX))
      | inr haY => exact (hag1 a ((memP_append a X Y).mpr (Or.inr haY))).trans (hY a haY)
    | inr haZ => exact hag2 a ((memP_append a X Z).mpr (Or.inr haZ))

/-- **Fagin's Theorem (1977)**. -/
theorem fagin_mvd_lossless_join {Attr Val : Type} [DecidableEq Attr]
    (H X Y : List Attr) (r : Relation Attr Val)
    (hXH : subsetP X H) (hYH : subsetP Y H) :
    satisfiesMVD H r X Y ↔ satisfiesJD H r [X ++ Y, X ++ diffL H (X ++ Y)] := by
  constructor
  · intro hmvd t hjoin
    match hjoin (X ++ Y) (Or.inl rfl),
          hjoin (X ++ diffL H (X ++ Y)) (Or.inr (Or.inl rfl)) with
    | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
      have hX : agreeOn X t1 t2 := by
        intro a ha
        have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
        have h2 := hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inl ha))
        exact h1.symm.trans h2
      match hmvd t1 t2 ht1 ht2 hX with
      | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
        refine ⟨t3, ht3, ?_⟩
        intro a haH
        cases hmem : memB a (X ++ Y) with
        | true =>
          have haXY : memP a (X ++ Y) := (memB_eq_true_iff a (X ++ Y)).mp hmem
          cases (memP_append a X Y).mp haXY with
          | inl haX => exact (hag1 a haXY).trans (h3X a haX).symm
          | inr haY => exact (hag1 a haXY).trans (h3Y a haY).symm
        | false =>
          have hnaXY : ¬ memP a (X ++ Y) := fun h =>
            Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr h))
          have haZ : memP a (diffL H (X ++ Y)) := (memP_diffL a H (X ++ Y)).mpr ⟨haH, hnaXY⟩
          exact (hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inr haZ))).trans
            (h3Z a haZ).symm
  · intro hjd t1 t2 ht1 ht2 hX
    let t := glue (X ++ Y) t1 t2
    have hjoin : inProjJoin r [X ++ Y, X ++ diffL H (X ++ Y)] t := by
      intro R hR
      cases hR with
      | inl hR1 =>
        rw [hR1]
        refine ⟨t1, ht1, ?_⟩
        intro a ha
        unfold t glue
        have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr ha
        rw [hm]
      | inr hRrest =>
        cases hRrest with
        | inl hR2 =>
          rw [hR2]
          refine ⟨t2, ht2, ?_⟩
          intro a ha
          unfold t glue
          cases (memP_append a X (diffL H (X ++ Y))).mp ha with
          | inl haX =>
            have haXY : memP a (X ++ Y) := (memP_append a X Y).mpr (Or.inl haX)
            have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr haXY
            rw [hm]
            exact hX a haX
          | inr haZ =>
            have hnaXY : ¬ memP a (X ++ Y) := ((memP_diffL a H (X ++ Y)).mp haZ).2
            cases hm : memB a (X ++ Y) with
            | false => rfl
            | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))
        | inr hnil => exact False.elim hnil
    match hjd t hjoin with
    | ⟨t3, ht3, hagH⟩ =>
      refine ⟨t3, ht3, ?_, ?_, ?_⟩
      · intro a haX
        have h1 := (hagH a (hXH a haX)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inl haX))
        rw [hm] at h1
        exact h1
      · intro a haY
        have h1 := (hagH a (hYH a haY)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inr haY))
        rw [hm] at h1
        exact h1
      · intro a haZ
        match (memP_diffL a H (X ++ Y)).mp haZ with
        | ⟨haH, hnaXY⟩ =>
          have h1 := (hagH a haH).symm
          unfold t glue at h1
          cases hm : memB a (X ++ Y) with
          | false => rw [hm] at h1; exact h1
          | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))


/-! ============================================================================
    SECTION 5: RELVAR SCHEMA, CLOSURE & CLASSICAL SPECTRUM (1NF .. BCNF)
    ============================================================================ -/

structure RelvarSchema (Attr Val : Type) where
  heading : List Attr
  domainOf : Attr → DomainDecl Val
  candidateKeys : List (List Attr)
  fds : List (FD Attr)
  mvds : List (MVD Attr)
  jds : List (JD Attr)
  extraConstraints : List (Relation Attr Val → Prop)

def satisfiesDomains {Attr Val : Type} (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  ∀ t, memP t r → ∀ a, memP a S.heading → (S.domainOf a).admits (t a)

def satisfiesKeys {Attr Val : Type} (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  ∀ K, memP K S.candidateKeys → satisfiesFD r K S.heading

def isLegalInstance {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  satisfiesDomains S r ∧
  satisfiesKeys S r ∧
  (∀ fd, memP fd S.fds → satisfiesFD r fd.lhs fd.rhs) ∧
  (∀ mvd, memP mvd S.mvds → satisfiesMVD S.heading r mvd.lhs mvd.rhs) ∧
  (∀ jd, memP jd S.jds → satisfiesJD S.heading r jd.comps) ∧
  (∀ c, memP c S.extraConstraints → c r)

def isSuperkey {Attr : Type} (keys : List (List Attr)) (X : List Attr) : Prop :=
  ∃ K, memP K keys ∧ subsetP K X

def isSuperkeyB {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (X : List Attr) : Bool :=
  anyB (fun K => subsetB K X) keys

theorem isSuperkeyB_eq_true_iff {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (X : List Attr) :
    isSuperkeyB keys X = true ↔ isSuperkey keys X := by
  unfold isSuperkeyB isSuperkey
  constructor
  · intro h
    match (anyB_eq_true_iff (fun K => subsetB K X) keys).mp h with
    | ⟨K, hK, hsub⟩ => exact ⟨K, hK, (subsetB_eq_true_iff K X).mp hsub⟩
  · intro ⟨K, hK, hsub⟩
    exact (anyB_eq_true_iff (fun K => subsetB K X) keys).mpr
      ⟨K, hK, (subsetB_eq_true_iff K X).mpr hsub⟩

def isPrime {Attr : Type} (keys : List (List Attr)) (A : Attr) : Prop :=
  ∃ K, memP K keys ∧ memP A K

def isPrimeB {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (A : Attr) : Bool :=
  anyB (fun K => memB A K) keys

theorem isPrimeB_eq_true_iff {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (A : Attr) :
    isPrimeB keys A = true ↔ isPrime keys A := by
  unfold isPrimeB isPrime
  constructor
  · intro h
    match (anyB_eq_true_iff (fun K => memB A K) keys).mp h with
    | ⟨K, hK, hmem⟩ => exact ⟨K, hK, (memB_eq_true_iff A K).mp hmem⟩
  · intro ⟨K, hK, hmem⟩
    exact (anyB_eq_true_iff (fun K => memB A K) keys).mpr
      ⟨K, hK, (memB_eq_true_iff A K).mpr hmem⟩

def CandidateKeysValid {Attr : Type} (H : List Attr) (keys : List (List Attr)) : Prop :=
  (∃ K, memP K keys) ∧
  (∀ K, memP K keys → subsetP K H) ∧
  (∀ K1 K2, memP K1 keys → memP K2 keys → ¬ properSubsetP K1 K2)

def fdClosureStep {Attr : Type} [DecidableEq Attr] : List (FD Attr) → List Attr → List Attr
  | [], acc => acc
  | fd :: rest, acc =>
    let next :=
      match subsetB fd.lhs acc with
      | true => acc ++ fd.rhs
      | false => acc
    fdClosureStep rest next

theorem fdClosureStep_mono {Attr : Type} [DecidableEq Attr] :
    ∀ (fds : List (FD Attr)) (acc1 acc2 : List Attr),
      subsetP acc1 acc2 → subsetP (fdClosureStep fds acc1) (fdClosureStep fds acc2)
  | [], _, _, hsub => hsub
  | fd :: rest, acc1, acc2, hsub => by
    unfold fdClosureStep
    cases h1 : subsetB fd.lhs acc1 with
    | true =>
      have hsub1 : subsetP fd.lhs acc1 := (subsetB_eq_true_iff fd.lhs acc1).mp h1
      have hsub2 : subsetP fd.lhs acc2 := subsetP_trans hsub1 hsub
      have h2 : subsetB fd.lhs acc2 = true := (subsetB_eq_true_iff fd.lhs acc2).mpr hsub2
      rw [h2]
      apply fdClosureStep_mono rest
      intro a ha
      cases (memP_append a acc1 fd.rhs).mp ha with
      | inl h => exact (memP_append a acc2 fd.rhs).mpr (Or.inl (hsub a h))
      | inr h => exact (memP_append a acc2 fd.rhs).mpr (Or.inr h)
    | false =>
      cases subsetB fd.lhs acc2 with
      | true =>
        apply fdClosureStep_mono rest
        intro a ha
        exact (memP_append a acc2 fd.rhs).mpr (Or.inl (hsub a ha))
      | false =>
        exact fdClosureStep_mono rest acc1 acc2 hsub

def fdClosureFuel {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) : Nat → List Attr → List Attr
  | 0, acc => acc
  | n + 1, acc => fdClosureFuel fds n (fdClosureStep fds acc)

theorem fdClosureFuel_mono {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) :
    ∀ (n : Nat) (acc1 acc2 : List Attr),
      subsetP acc1 acc2 → subsetP (fdClosureFuel fds n acc1) (fdClosureFuel fds n acc2)
  | 0, _, _, hsub => hsub
  | n + 1, acc1, acc2, hsub =>
    fdClosureFuel_mono fds n _ _ (fdClosureStep_mono fds acc1 acc2 hsub)

def fdClosure {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) : List Attr :=
  fdClosureFuel fds fds.length X

def fdEntailsAttrB {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Bool :=
  memB A (fdClosure fds X)

def fdEntailsAttrP {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Prop :=
  fdEntailsAttrB fds X A = true

def fdEntailsSetP {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X Y : List Attr) : Prop :=
  subsetP Y (fdClosure fds X)

theorem fdEntailsAttrB_mono {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (A : Attr) {X1 X2 : List Attr}
    (hsub : subsetP X1 X2) (h1 : fdEntailsAttrB fds X1 A = true) :
    fdEntailsAttrB fds X2 A = true := by
  unfold fdEntailsAttrB fdClosure at *
  have hm := (memB_eq_true_iff A _).mp h1
  have hmono := fdClosureFuel_mono fds fds.length X1 X2 hsub
  exact (memB_eq_true_iff A _).mpr (hmono A hm)

def prune {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    List Attr → List Attr → List Attr
  | [], cur => cur
  | x :: rest, cur =>
    let dropped := removeElem x cur
    match entailsB dropped A with
    | true => prune entailsB A rest dropped
    | false => prune entailsB A rest cur

theorem prune_subset {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    ∀ (cs cur : List Attr), subsetP (prune entailsB A cs cur) cur
  | [], cur => subsetP_refl cur
  | x :: rest, cur => by
    unfold prune
    cases entailsB (removeElem x cur) A with
    | true =>
      exact subsetP_trans (prune_subset entailsB A rest (removeElem x cur))
        (removeElem_subset x cur)
    | false =>
      exact prune_subset entailsB A rest cur

theorem prune_entails {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    ∀ (cs cur : List Attr),
      entailsB cur A = true → entailsB (prune entailsB A cs cur) A = true
  | [], _, h => h
  | x :: rest, cur, h => by
    unfold prune
    cases hd : entailsB (removeElem x cur) A with
    | true => exact prune_entails entailsB A rest (removeElem x cur) hd
    | false => exact prune_entails entailsB A rest cur h

theorem mono_false {Attr : Type} (p : List Attr → Bool)
    (hmono : ∀ u v, subsetP u v → p u = true → p v = true)
    {u v : List Attr} (hsub : subsetP u v) (hf : p v = false) : p u = false := by
  cases hu : p u with
  | false => rfl
  | true =>
    have hv := hmono u v hsub hu
    rw [hf] at hv
    exact Bool.noConfusion hv

theorem prune_minimal_aux {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr)
    (hmono : ∀ u v, subsetP u v → entailsB u A = true → entailsB v A = true) :
    ∀ (cs cur : List Attr),
      (∀ y, memP y cur → ¬ memP y cs → entailsB (removeElem y cur) A = false) →
      ∀ y, memP y (prune entailsB A cs cur) →
        entailsB (removeElem y (prune entailsB A cs cur)) A = false
  | [], cur, hinv, y, hy => hinv y hy (fun h => False.elim h)
  | x :: rest, cur, hinv, y, hy => by
    unfold prune at hy ⊢
    cases hd : entailsB (removeElem x cur) A with
    | true =>
      rw [hd] at hy
      apply prune_minimal_aux entailsB A hmono rest (removeElem x cur) _ y hy
      intro z hz hnr
      match (memP_removeElem z x cur).mp hz with
      | ⟨hzcur, hzx⟩ =>
        have hnc : ¬ memP z (x :: rest) := fun hm => hm.elim hzx hnr
        have hf : entailsB (removeElem z cur) A = false := hinv z hzcur hnc
        exact mono_false (fun u => entailsB u A) hmono
          (removeElem_mono z (removeElem_subset x cur)) hf
    | false =>
      rw [hd] at hy
      apply prune_minimal_aux entailsB A hmono rest cur _ y hy
      intro z hzcur hnr
      cases decEq z x with
      | isTrue hzx => rw [hzx]; exact hd
      | isFalse hzx => exact hinv z hzcur (fun hm => hm.elim hzx hnr)

theorem minimize_fd_exists {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr)
    (hmono : ∀ u v, subsetP u v → entailsB u A = true → entailsB v A = true)
    (X : List Attr) (hX : entailsB X A = true) :
    ∃ Y : List Attr,
      subsetP Y X ∧
      entailsB Y A = true ∧
      ∀ Z : List Attr, properSubsetP Z Y → ¬ (entailsB Z A = true) := by
  let Y := prune entailsB A X X
  refine ⟨Y, prune_subset entailsB A X X, prune_entails entailsB A X X hX, ?_⟩
  intro Z ⟨hZY, hnYZ⟩ hZ
  match exists_not_mem_of_not_subsetP Y Z hnYZ with
  | ⟨y, hyY, hnyZ⟩ =>
    have hZsub : subsetP Z (removeElem y Y) := by
      intro a haZ
      refine (memP_removeElem a y Y).mpr ⟨hZY a haZ, ?_⟩
      intro hay
      rw [hay] at haZ
      exact hnyZ haZ
    have hrem_true : entailsB (removeElem y Y) A = true := hmono Z _ hZsub hZ
    have hrem_false : entailsB (removeElem y Y) A = false :=
      prune_minimal_aux entailsB A hmono X X (fun _ h1 h2 => False.elim (h2 h1)) y hyY
    rw [hrem_false] at hrem_true
    exact Bool.noConfusion hrem_true

/-- **1NF (`nf.classical.1nf`)**. -/
structure Is1NF {Attr Val : Type} (S : RelvarSchema Attr Val) : Prop where
  allScalar : ∀ a, memP a S.heading → (S.domainOf a).kind = DomainKind.scalar
  keysValid : CandidateKeysValid S.heading S.candidateKeys

def is_1nf_compliant {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) : Bool :=
  let scalarOk := allB (fun a => match (S.domainOf a).kind with | .scalar => true | _ => false) S.heading
  let nonEmptyKeys := match S.candidateKeys with | [] => false | _ :: _ => true
  let keysInHeading := allB (fun K => subsetB K S.heading) S.candidateKeys
  let keysMinimal := allB (fun K1 => allB (fun K2 => !(properSubsetB K1 K2)) S.candidateKeys) S.candidateKeys
  scalarOk && nonEmptyKeys && keysInHeading && keysMinimal

/-- **2NF (`nf.classical.2nf`)**. -/
structure Is2NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  noPartialDep :
    ∀ K K' : List Attr, ∀ A : Attr,
      memP K S.candidateKeys →
      properSubsetP K' K →
      memP A S.heading →
      ¬ isPrime S.candidateKeys A →
      ¬ fdEntailsAttrP S.fds K' A

theorem twoNF_implies_1nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is2NF S) : Is1NF S := h.base1NF

/-- **3NF — Codd (`nf.classical.3nf`)**. -/
structure Is3NF_Codd {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base2NF : Is2NF S
  noTransitiveDep :
    ∀ K X : List Attr, ∀ A : Attr,
      memP K S.candidateKeys →
      subsetP X S.heading →
      memP A S.heading →
      fdEntailsSetP S.fds K X →
      fdEntailsAttrP S.fds X A →
      ¬ isSuperkey S.candidateKeys X →
      ¬ memP A K →
      ¬ memP A X →
      isPrime S.candidateKeys A

/-- **3NF — Zaniolo (`nf.classical.3nf`)**. -/
structure Is3NF_Zaniolo {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  superkeyOrPrime :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X ∨ isPrime S.candidateKeys A

def is_3nf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialSingleFDs : List (SingleFD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => isPrimeB candidateKeys fd.rhs) nonTrivialSingleFDs

def is_3nf_compliant_fds {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => allB (fun a => isPrimeB candidateKeys a) fd.rhs) nonTrivialFDs

theorem threeNF_implies_2nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is3NF_Zaniolo S) : Is2NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro K K' A hK hprop hAH hnp hdep
  have hKH : subsetP K S.heading := h.base1NF.keysValid.2.1 K hK
  have hK'H : subsetP K' S.heading := subsetP_trans hprop.1 hKH
  have hAnK' : ¬ memP A K' := fun hmem => hnp ⟨K, hK, hprop.1 A hmem⟩
  cases h.superkeyOrPrime K' A hK'H hAH hAnK' hdep with
  | inr hp => exact hnp hp
  | inl ⟨K2, hK2, hK2K'⟩ =>
    have hK2K : properSubsetP K2 K := by
      refine ⟨subsetP_trans hK2K' hprop.1, fun hKK2 => ?_⟩
      exact hprop.2 (subsetP_trans hKK2 hK2K')
    exact h.base1NF.keysValid.2.2 K2 K hK2 hK hK2K

theorem codd_iff_zaniolo_3nf {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val)
    (hKeyDet : ∀ K, memP K S.candidateKeys → fdEntailsSetP S.fds K S.heading) :
    Is3NF_Codd S ↔ Is3NF_Zaniolo S := by
  constructor
  · intro hCodd
    refine ⟨hCodd.base2NF.base1NF, ?_⟩
    intro X A hXH hAH hAnX hdep
    cases hsk : isSuperkeyB S.candidateKeys X with
    | true => exact Or.inl ((isSuperkeyB_eq_true_iff S.candidateKeys X).mp hsk)
    | false =>
      have hnsk : ¬ isSuperkey S.candidateKeys X := fun h =>
        Bool.noConfusion (hsk.symm.trans ((isSuperkeyB_eq_true_iff S.candidateKeys X).mpr h))
      cases hpr : isPrimeB S.candidateKeys A with
      | true => exact Or.inr ((isPrimeB_eq_true_iff S.candidateKeys A).mp hpr)
      | false =>
        have hnp : ¬ isPrime S.candidateKeys A := fun h =>
          Bool.noConfusion (hpr.symm.trans ((isPrimeB_eq_true_iff S.candidateKeys A).mpr h))
        match hCodd.base2NF.base1NF.keysValid.1 with
        | ⟨K, hK⟩ =>
          have hKX : fdEntailsSetP S.fds K X := subsetP_trans hXH (hKeyDet K hK)
          have hAnK : ¬ memP A K := fun hmem => hnp ⟨K, hK, hmem⟩
          exact Or.inr (hCodd.noTransitiveDep K X A hK hXH hAH hKX hdep hnsk hAnK hAnX)
  · intro hZan
    refine ⟨threeNF_implies_2nf hZan, ?_⟩
    intro K X A _ hXH hAH _ hdep hnsk _ hAnX
    cases hZan.superkeyOrPrime X A hXH hAH hAnX hdep with
    | inl hsk => exact False.elim (hnsk hsk)
    | inr hp => exact hp

/-- **EKNF (`nf.classical.eknf`)**. -/
def IsElementaryFD {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Prop :=
  ¬ memP A X ∧
  fdEntailsAttrP fds X A ∧
  ∀ Y : List Attr, properSubsetP Y X → ¬ fdEntailsAttrP fds Y A

def IsElementaryKey {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (K : List Attr) : Prop :=
  memP K S.candidateKeys ∧ ∃ A : Attr, memP A S.heading ∧ IsElementaryFD S.fds K A

def IsElementaryKeyAttr {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (A : Attr) : Prop :=
  ∃ K : List Attr, IsElementaryKey S K ∧ memP A K

structure IsEKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  eknfCond :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      IsElementaryFD S.fds X A →
      isSuperkey S.candidateKeys X ∨ IsElementaryKeyAttr S A

def is_eknf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys elementaryKeys : List (List Attr))
    (elementaryFDs : List (SingleFD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => isPrimeB elementaryKeys fd.rhs) elementaryFDs

/-- **BCNF (`nf.classical.bcnf`)**. -/
structure IsBCNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfCond :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X

def is_bcnf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd => isSuperkeyB candidateKeys fd.lhs) nonTrivialFDs

theorem bcnf_implies_3nf {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) :
    is_bcnf_compliant candidateKeys nonTrivialFDs = true →
    is_3nf_compliant_fds candidateKeys nonTrivialFDs = true := by
  intro h
  apply (allB_eq_true_iff _ nonTrivialFDs).mpr
  intro fd hfd
  have hsk : isSuperkeyB candidateKeys fd.lhs = true :=
    (allB_eq_true_iff _ nonTrivialFDs).mp h fd hfd
  cases hcur : isSuperkeyB candidateKeys fd.lhs with
  | true => rfl
  | false => rw [hcur] at hsk; exact Bool.noConfusion hsk

theorem bcnf_implies_eknf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsBCNF S) : IsEKNF S := by
  refine ⟨h.base1NF, ?_⟩
  intro X A hXH hAH ⟨hAnX, hdep, _⟩
  exact Or.inl (h.bcnfCond X A hXH hAH hAnX hdep)

theorem eknf_implies_3nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsEKNF S) : Is3NF_Zaniolo S := by
  refine ⟨h.base1NF, ?_⟩
  intro X A hXH hAH hAnX hdep
  have hmono : ∀ u v, subsetP u v → fdEntailsAttrB S.fds u A = true → fdEntailsAttrB S.fds v A = true :=
    fun _ _ hsub hu => fdEntailsAttrB_mono S.fds A hsub hu
  match minimize_fd_exists (fdEntailsAttrB S.fds) A hmono X hdep with
  | ⟨Y, hYX, hYdep, hYmin⟩ =>
    have hAnY : ¬ memP A Y := fun hmem => hAnX (hYX A hmem)
    have hYH : subsetP Y S.heading := subsetP_trans hYX hXH
    have hElem : IsElementaryFD S.fds Y A := ⟨hAnY, hYdep, hYmin⟩
    cases h.eknfCond Y A hYH hAH hElem with
    | inl ⟨K, hK, hKY⟩ => exact Or.inl ⟨K, hK, subsetP_trans hKY hYX⟩
    | inr ⟨K, ⟨hK, _⟩, hAK⟩ => exact Or.inr ⟨K, hK, hAK⟩


/-! ============================================================================
    SECTION 6: HIGHER CLASSICAL SPECTRUM (4NF, ETNF, RFNF, SKNF, 5NF, 6NF, DKNF)
    ============================================================================ -/

def SemEntailsFD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (X Y : List Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesFD r X Y

def SemEntailsMVD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (X Y : List Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesMVD S.heading r X Y

def SemEntailsJD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (jd : JD Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesJD S.heading r jd.comps

def IsTrivialMVD {Attr : Type} (H X Y : List Attr) : Prop :=
  subsetP Y X ∨ subsetP H (X ++ Y)

def IsTrivialJD {Attr : Type} (H : List Attr) (jd : JD Attr) : Prop :=
  ∃ R, memP R jd.comps ∧ subsetP H R

def IsCoveringJD {Attr : Type} (H : List Attr) (jd : JD Attr) : Prop :=
  subsetP H (unionAll jd.comps)

def JDImpliedByKeys {Attr Val : Type}
    (S : RelvarSchema Attr Val) (jd : JD Attr) : Prop :=
  ∀ r, satisfiesDomains S r → satisfiesKeys S r → satisfiesJD S.heading r jd.comps

structure IsBCNF_Sem {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfSemCond :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ subsetP Y X →
      SemEntailsFD S X Y →
      isSuperkey S.candidateKeys X

/-- **4NF (`nf.classical.4nf`)**. -/
structure Is4NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  mvdSuperkey :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ IsTrivialMVD S.heading X Y →
      SemEntailsMVD S X Y →
      isSuperkey S.candidateKeys X

/-- **ETNF (`nf.classical.etnf`)**. -/
structure IsETNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  etnfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      ∃ R, memP R jd.comps ∧ isSuperkey S.candidateKeys R

def is_etnf_jd_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  anyB (isSuperkeyB candidateKeys) jd.comps

/-- **RFNF / KCNF (`nf.classical.rfnf`)**. -/
structure IsRFNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  rfnfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      subsetP S.heading (unionAll (filterL (isSuperkeyB S.candidateKeys) jd.comps))

def is_rfnf_jd_compliant {Attr : Type} [DecidableEq Attr]
    (heading : List Attr) (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  subsetB heading (unionAll (filterL (isSuperkeyB candidateKeys) jd.comps))

/-- **SKNF / 5NFR (`nf.classical.sknf`)**. -/
structure IsSKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  sknfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      ∀ R, memP R jd.comps → isSuperkey S.candidateKeys R

def isSKNF_JD {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  allB (fun R => isSuperkeyB candidateKeys R) jd.comps

/-- **5NF / PJNF (`nf.classical.5nf`)**. -/
structure Is5NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  jdImplied :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      SemEntailsJD S jd →
      JDImpliedByKeys S jd

/-- **6NF (`nf.classical.6nf`)**. -/
structure Is6NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  onlyTrivialJD :
    ∀ jd : JD Attr, SemEntailsJD S jd → IsTrivialJD S.heading jd

/-- **DKNF (`nf.classical.dknf`)**. -/
structure IsDKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  allConstraintsFromDomainKey :
    ∀ P : Relation Attr Val → Prop,
      (∀ r, isLegalInstance S r → P r) →
      (∀ r, satisfiesDomains S r → satisfiesKeys S r → P r)

def is_dknf_fd_fragment_compliant {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (nonTrivialFDs : List (FD Attr)) : Bool :=
  is_1nf_compliant S && is_bcnf_compliant S.candidateKeys nonTrivialFDs

theorem dknf_fd_fragment_iff {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (nonTrivialFDs : List (FD Attr)) :
    is_dknf_fd_fragment_compliant S nonTrivialFDs = true ↔
      is_1nf_compliant S = true ∧ is_bcnf_compliant S.candidateKeys nonTrivialFDs = true := by
  unfold is_dknf_fd_fragment_compliant
  cases is_1nf_compliant S <;> cases is_bcnf_compliant S.candidateKeys nonTrivialFDs <;>
    exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem sknf_implies_rfnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsSKNF S) : IsRFNF S := by
  refine ⟨h.baseBCNF, ?_⟩
  intro jd hnt hcov hent a haH
  match (memP_unionAll a jd.comps).mp (hcov a haH) with
  | ⟨R, hR, haR⟩ =>
    have hsk : isSuperkey S.candidateKeys R := h.sknfCond jd hnt hcov hent R hR
    have hskB : isSuperkeyB S.candidateKeys R = true := (isSuperkeyB_eq_true_iff _ _).mpr hsk
    exact (memP_unionAll a _).mpr ⟨R, (memP_filterL _ R jd.comps).mpr ⟨hR, hskB⟩, haR⟩

theorem rfnf_implies_etnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (hNonEmpty : ∃ a, memP a S.heading)
    (h : IsRFNF S) : IsETNF S := by
  refine ⟨h.baseBCNF, ?_⟩
  intro jd hnt hcov hent
  match hNonEmpty with
  | ⟨a, haH⟩ =>
    have haU := h.rfnfCond jd hnt hcov hent a haH
    match (memP_unionAll a _).mp haU with
    | ⟨R, hRf, _⟩ =>
      match (memP_filterL _ R jd.comps).mp hRf with
      | ⟨hR, hskB⟩ => exact ⟨R, hR, (isSuperkeyB_eq_true_iff _ _).mp hskB⟩

theorem etnf_implies_4nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsETNF S) : Is4NF S := by
  refine ⟨h.baseBCNF.base1NF, ?_⟩
  intro X Y hXH hYH hntMVD hmvd
  have hNotYX : ¬ subsetP Y X := fun hsub => hntMVD (Or.inl hsub)
  have hNotHXY : ¬ subsetP S.heading (X ++ Y) := fun hsub => hntMVD (Or.inr hsub)
  let Z := diffL S.heading (X ++ Y)
  have hZH : subsetP Z S.heading := fun a ha => ((memP_diffL a S.heading (X ++ Y)).mp ha).1
  let jd : JD Attr := ⟨[X ++ Y, X ++ Z]⟩
  have hJDent : SemEntailsJD S jd := fun r hr =>
    (fagin_mvd_lossless_join S.heading X Y r hXH hYH).mp (hmvd r hr)
  have hJDcov : IsCoveringJD S.heading jd := by
    intro a haH
    cases hm : memB a (X ++ Y) with
    | true =>
      exact (memP_unionAll a jd.comps).mpr
        ⟨X ++ Y, Or.inl rfl, (memB_eq_true_iff a (X ++ Y)).mp hm⟩
    | false =>
      have hna : ¬ memP a (X ++ Y) := fun hp =>
        Bool.noConfusion (hm.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr hp))
      have haZ : memP a Z := (memP_diffL a S.heading (X ++ Y)).mpr ⟨haH, hna⟩
      exact (memP_unionAll a jd.comps).mpr
        ⟨X ++ Z, Or.inr (Or.inl rfl), (memP_append a X Z).mpr (Or.inr haZ)⟩
  have hJDnt : ¬ IsTrivialJD S.heading jd := by
    intro ⟨R, hR, hHR⟩
    cases hR with
    | inl hR1 => rw [hR1] at hHR; exact hNotHXY hHR
    | inr hRrest =>
      cases hRrest with
      | inl hR2 =>
        rw [hR2] at hHR
        match exists_not_mem_of_not_subsetP Y X hNotYX with
        | ⟨y, hyY, hnyX⟩ =>
          cases (memP_append y X Z).mp (hHR y (hYH y hyY)) with
          | inl hyX => exact hnyX hyX
          | inr hyZ =>
            exact ((memP_diffL y S.heading (X ++ Y)).mp hyZ).2
              ((memP_append y X Y).mpr (Or.inr hyY))
      | inr hnil => exact False.elim hnil
  match h.etnfCond jd hJDnt hJDcov hJDent with
  | ⟨R, hR, ⟨K, hK, hKR⟩⟩ =>
    cases hR with
    | inl hR1 =>
      rw [hR1] at hKR
      have hNotZX : ¬ subsetP Z X := by
        intro hZX
        match exists_not_mem_of_not_subsetP S.heading (X ++ Y) hNotHXY with
        | ⟨z, hzH, hnzXY⟩ =>
          have hzZ : memP z Z := (memP_diffL z S.heading (X ++ Y)).mpr ⟨hzH, hnzXY⟩
          exact hnzXY ((memP_append z X Y).mpr (Or.inl (hZX z hzZ)))
      have hSemXZ : SemEntailsFD S X Z := by
        intro r hr t1 t2 ht1 ht2 hAgX
        match hmvd r hr t1 t2 ht1 ht2 hAgX with
        | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
          have hAgK : agreeOn K t3 t1 := by
            intro a haK
            cases (memP_append a X Y).mp (hKR a haK) with
            | inl haX => exact h3X a haX
            | inr haY => exact h3Y a haY
          have hAgH : agreeOn S.heading t3 t1 := hr.2.1 K hK t3 t1 ht3 ht1 hAgK
          intro a haZ
          exact (hAgH a (hZH a haZ)).symm.trans (h3Z a haZ)
      exact h.baseBCNF.bcnfSemCond X Z hXH hZH hNotZX hSemXZ
    | inr hRrest =>
      cases hRrest with
      | inl hR2 =>
        rw [hR2] at hKR
        have hSemXY : SemEntailsFD S X Y := by
          intro r hr t1 t2 ht1 ht2 hAgX
          match hmvd r hr t1 t2 ht1 ht2 hAgX with
          | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
            have hAgK : agreeOn K t3 t2 := by
              intro a haK
              cases (memP_append a X Z).mp (hKR a haK) with
              | inl haX => exact (h3X a haX).trans (hAgX a haX)
              | inr haZ => exact h3Z a haZ
            have hAgH : agreeOn S.heading t3 t2 := hr.2.1 K hK t3 t2 ht3 ht2 hAgK
            intro a haY
            exact (h3Y a haY).symm.trans (hAgH a (hYH a haY))
        exact h.baseBCNF.bcnfSemCond X Y hXH hYH hNotYX hSemXY
      | inr hnil => exact False.elim hnil

theorem sixNF_implies_fiveNF {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is6NF S) : Is5NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro jd hnt hent
  exact False.elim (hnt (h.onlyTrivialJD jd hent))

theorem dknf_implies_fiveNF {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsDKNF S) : Is5NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro jd _ hent
  exact h.allConstraintsFromDomainKey (fun r => satisfiesJD S.heading r jd.comps) hent

theorem fourNF_implies_bcnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    (hKeyComplete : ∀ X, subsetP X S.heading → SemEntailsFD S X S.heading → isSuperkey S.candidateKeys X)
    (h4 : Is4NF S) : IsBCNF_Sem S := by
  refine ⟨h4.base1NF, ?_⟩
  intro X Y hXH hYH hNotYX hfd
  cases hcov : subsetB S.heading (X ++ Y) with
  | true =>
    have hHXY : subsetP S.heading (X ++ Y) := (subsetB_eq_true_iff S.heading (X ++ Y)).mp hcov
    apply hKeyComplete X hXH
    intro r hr t1 t2 ht1 ht2 hAgX a haH
    cases (memP_append a X Y).mp (hHXY a haH) with
    | inl haX => exact hAgX a haX
    | inr haY => exact hfd r hr t1 t2 ht1 ht2 hAgX a haY
  | false =>
    have hNotHXY : ¬ subsetP S.heading (X ++ Y) := fun h =>
      Bool.noConfusion (hcov.symm.trans ((subsetB_eq_true_iff S.heading (X ++ Y)).mpr h))
    have hntMVD : ¬ IsTrivialMVD S.heading X Y := fun h => h.elim hNotYX hNotHXY
    have hmvd : SemEntailsMVD S X Y := fun r hr => fd_implies_mvd S.heading r X Y (hfd r hr)
    exact h4.mvdSuperkey X Y hXH hYH hntMVD hmvd

/-- Purely inductive separating witnesses (kernel-reducible across all Lean 4 versions). -/
inductive AttrSJT where | S | J | T deriving DecidableEq, Repr
def sjtKeys : List (List AttrSJT) := [[.S, .J], [.S, .T]]
def sjtFDs : List (FD AttrSJT) := [⟨[.S, .J], [.T]⟩, ⟨[.T], [.J]⟩]
theorem sjt_is_3nf : is_3nf_compliant_fds sjtKeys sjtFDs = true := rfl
theorem sjt_not_bcnf : is_bcnf_compliant sjtKeys sjtFDs = false := rfl

inductive AttrABC where | A | B | C deriving DecidableEq, Repr
def parityHeading : List AttrABC := [.A, .B, .C]
def parityKeys : List (List AttrABC) := [[.A, .B], [.B, .C], [.A, .C]]
def parityJD : JD AttrABC := ⟨[[.A, .B], [.B, .C], [.A, .C]]⟩

def mkTuple3 (a b c : Bool) : Tuple AttrABC Bool
  | .A => a | .B => b | .C => c

def parityRel : Relation AttrABC Bool :=
  [ mkTuple3 false false false, mkTuple3 false true true
  , mkTuple3 true false true,   mkTuple3 true true false ]

def spuriousTuple : Tuple AttrABC Bool := mkTuple3 false false true

theorem parity_satisfies_sknf : isSKNF_JD parityKeys parityJD = true := rfl

theorem parity_satisfies_all_keys :
    ∀ K, memP K parityKeys → satisfiesFD parityRel K parityHeading := by
  intro K hK
  cases hK with
  | inl hAB => rw [hAB]; exact satisfiesFDB_sound parityRel [.A, .B] parityHeading rfl
  | inr hr1 =>
    cases hr1 with
    | inl hBC => rw [hBC]; exact satisfiesFDB_sound parityRel [.B, .C] parityHeading rfl
    | inr hr2 =>
      cases hr2 with
      | inl hAC => rw [hAC]; exact satisfiesFDB_sound parityRel [.A, .C] parityHeading rfl
      | inr hnil => exact False.elim hnil

theorem sknf_not_imply_5nf_parity_witness :
    ¬ satisfiesJD parityHeading parityRel parityJD.comps := by
  have hjoin : inProjJoin parityRel parityJD.comps spuriousTuple := by
    intro R hR
    cases hR with
    | inl hAB =>
      rw [hAB]; exact ⟨mkTuple3 false false false, Or.inl rfl,
        (agreeOnB_eq_true_iff [.A, .B] spuriousTuple (mkTuple3 false false false)).mp rfl⟩
    | inr hr1 =>
      cases hr1 with
      | inl hBC =>
        rw [hBC]; exact ⟨mkTuple3 true false true, Or.inr (Or.inr (Or.inl rfl)),
          (agreeOnB_eq_true_iff [.B, .C] spuriousTuple (mkTuple3 true false true)).mp rfl⟩
      | inr hr2 =>
        cases hr2 with
        | inl hAC =>
          rw [hAC]; exact ⟨mkTuple3 false true true, Or.inr (Or.inl rfl),
            (agreeOnB_eq_true_iff [.A, .C] spuriousTuple (mkTuple3 false true true)).mp rfl⟩
        | inr hnil => exact False.elim hnil
  intro hjd
  match hjd spuriousTuple hjoin with
  | ⟨t', ht', hag⟩ =>
    cases ht' with
    | inl h1 => rw [h1] at hag; exact Bool.noConfusion (hag .C (Or.inr (Or.inr (Or.inl rfl))))
    | inr hr1 =>
      cases hr1 with
      | inl h2 => rw [h2] at hag; exact Bool.noConfusion (hag .B (Or.inr (Or.inl rfl)))
      | inr hr2 =>
        cases hr2 with
        | inl h3 => rw [h3] at hag; exact Bool.noConfusion (hag .A (Or.inl rfl))
        | inr hr3 =>
          cases hr3 with
          | inl h4 => rw [h4] at hag; exact Bool.noConfusion (hag .A (Or.inl rfl))
          | inr hnil => exact False.elim hnil


/-! ============================================================================
    SECTION 7: NF2 NESTED RELATION ALGEBRA (`nf.classical.nf2` — SCHEK & SCHOLL)
    ============================================================================ -/

inductive RouteNF2 where
  | AcceptNestedCarrier
  | RejectUndeclaredRepeatingGroup
  | RejectUnkeyedNestedGroup
  | RequireUnnesting
  | RequireBasicDependencyDeclaration
  deriving DecidableEq, Repr

def RouteNF2.toCanonical : RouteNF2 → CanonicalTerminal
  | .AcceptNestedCarrier => .Preserve
  | .RejectUndeclaredRepeatingGroup => .Reject
  | .RejectUnkeyedNestedGroup => .Reject
  | .RequireUnnesting => .Decompose
  | .RequireBasicDependencyDeclaration => .Refuse

def unnestOne {K A B : Type} (k : K) (a : A) : List B → List (K × A × B)
  | [] => []
  | b :: bs => (k, a, b) :: unnestOne k a bs

def unnestNF2 {K A B : Type} : List (K × A × List B) → List (K × A × B)
  | [] => []
  | (k, a, bs) :: rest => unnestOne k a bs ++ unnestNF2 rest

def insertContig {K A B : Type} [DecidableEq K] (k : K) (a : A) (b : B) :
    List (K × A × List B) → List (K × A × List B)
  | [] => [(k, a, [b])]
  | (k', a', bs) :: rest =>
    match decEq k k' with
    | isTrue _ => (k', a', b :: bs) :: rest
    | isFalse _ => (k, a, [b]) :: (k', a', bs) :: rest

def nestNF2 {K A B : Type} [DecidableEq K] : List (K × A × B) → List (K × A × List B)
  | [] => []
  | (k, a, b) :: rest => insertContig k a b (nestNF2 rest)

def IsPartitionedNF {K A B : Type} : List (K × A × List B) → Prop
  | [] => True
  | (_, _, []) :: _ => False
  | [(_, _, _ :: _)] => True
  | (k1, _, _ :: _) :: (k2, a2, bs2) :: rest =>
    k1 ≠ k2 ∧ IsPartitionedNF ((k2, a2, bs2) :: rest)

private theorem nestNF2_unnestOne_eq {K A B : Type} [DecidableEq K]
    (k : K) (a : A) (tail : List (K × A × List B))
    (hinv : nestNF2 (unnestNF2 tail) = tail)
    (htail : ∀ k' a' bs' rest', tail = (k', a', bs') :: rest' → k ≠ k') :
    ∀ (b : B) (bs : List B),
      nestNF2 (unnestOne k a (b :: bs) ++ unnestNF2 tail) = (k, a, b :: bs) :: tail
  | b, [] => by
    change insertContig k a b (nestNF2 (unnestNF2 tail)) = (k, a, [b]) :: tail
    rw [hinv]
    cases tail with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨k', a', bs'⟩
      unfold insertContig
      have hne : k ≠ k' := htail k' a' bs' rest rfl
      cases decEq k k' with
      | isTrue heq => exact False.elim (hne heq)
      | isFalse _ => rfl
  | b1, b2 :: bs => by
    have ih := nestNF2_unnestOne_eq k a tail hinv htail b2 bs
    change insertContig k a b1 (nestNF2 (unnestOne k a (b2 :: bs) ++ unnestNF2 tail)) =
           (k, a, b1 :: b2 :: bs) :: tail
    rw [ih]
    unfold insertContig
    cases decEq k k with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne rfl)

/-- **Schek & Scholl (1986) PNF Inversion Theorem (`nf2.nest_unnest_algebraic_isomorphism`)**. -/
theorem nf2_nest_unnest_pnf {K A B : Type} [DecidableEq K] :
    ∀ r : List (K × A × List B), IsPartitionedNF r → nestNF2 (unnestNF2 r) = r
  | [], _ => rfl
  | (_, _, []) :: _, hpnf => False.elim hpnf
  | [(k, a, b :: bs)], _ =>
    nestNF2_unnestOne_eq k a [] rfl (fun _ _ _ _ h => List.noConfusion h) b bs
  | (k1, a1, b1 :: bs1) :: (k2, a2, bs2) :: rest, ⟨hne, hrest⟩ =>
    let tail := (k2, a2, bs2) :: rest
    have ih : nestNF2 (unnestNF2 tail) = tail := nf2_nest_unnest_pnf tail hrest
    nestNF2_unnestOne_eq k1 a1 tail ih
      (fun k' a' bs' rest' heq => by cases heq; exact hne) b1 bs1


/-! ============================================================================
    SECTION 8: BRIDGE & OPERATIONAL SQL (`WIR-Relvar Bridge`, `SQL-TOTAL`)
    ============================================================================ -/

inductive WIRCol where | source_id | target_id deriving DecidableEq, Repr

inductive RouteWIRBridge where
  | AcceptBridgedRelvar | RejectUntypedAttribute | RejectKeylessRelvar | RequireClassical1NF
  deriving DecidableEq, Repr

def RouteWIRBridge.toCanonical : RouteWIRBridge → CanonicalTerminal
  | .AcceptBridgedRelvar => .Preserve
  | .RejectUntypedAttribute => .Reject
  | .RejectKeylessRelvar => .Reject
  | .RequireClassical1NF => .Lift

def wirToRelvar {V : Type} (edges : List (V × V)) : Relation WIRCol V :=
  edges.map (fun p => fun col => match col with | .source_id => p.1 | .target_id => p.2)

def relvarToWIR {V : Type} (r : Relation WIRCol V) : List (V × V) :=
  r.map (fun t => (t .source_id, t .target_id))

theorem wir_bridge_lossless {V : Type} (edges : List (V × V)) :
    relvarToWIR (wirToRelvar edges) = edges := by
  induction edges with
  | nil => rfl
  | cons p ps ih =>
    unfold wirToRelvar relvarToWIR at *
    dsimp [List.map]
    rw [ih]

inductive RouteSQLTotal where
  | PreserveDeclaredProfile | RejectNullFact | RejectCarrierMismatch | RequireSemanticDependencies
  deriving DecidableEq, Repr

def RouteSQLTotal.toCanonical : RouteSQLTotal → CanonicalTerminal
  | .PreserveDeclaredProfile => .Preserve
  | .RejectNullFact => .Reject
  | .RejectCarrierMismatch => .Reject
  | .RequireSemanticDependencies => .Refuse

structure SQLTotalityCheck (Id : Type) where
  hasNullInProtectedFact : Bool
  declaredCandidates : List Id
  evaluatedCandidates : List Id
  semanticDepsDeclared : Bool

def routeSQLTotal {Id : Type} [DecidableEq Id] (c : SQLTotalityCheck Id) : RouteSQLTotal :=
  if c.hasNullInProtectedFact then .RejectNullFact
  else if !(subsetB c.declaredCandidates c.evaluatedCandidates &&
            subsetB c.evaluatedCandidates c.declaredCandidates &&
            decide (c.declaredCandidates.length = c.evaluatedCandidates.length)) then
    .RejectCarrierMismatch
  else if !c.semanticDepsDeclared then .RequireSemanticDependencies
  else .PreserveDeclaredProfile


/-! ============================================================================
    SECTION 9: CHANGE, COCHAIN, HODGE, TOPOLOGY & AGENT-STATE COHOMOLOGY
    (`BQNF`, `BQNF-FSP`, `GBQNF`, `MSSN-BQNF`, `RATIONAL_QUOTIENT`,
     `SIGN_SWITCHING`, `DHNF`, `TSNF`, `ASCNF`)
    ============================================================================ -/

structure CochainComplex (C0 C1 C2 : Type) where
  zero1 : C1
  zero2 : C2
  d0 : C0 → C1
  d1 : C1 → C2
  nilpotent : ∀ α : C0, d1 (d0 α) = zero2

def CochainComplex.IsExact {C0 C1 C2 : Type} (K : CochainComplex C0 C1 C2) (ω : C1) : Prop :=
  ∃ α : C0, K.d0 α = ω

def CochainComplex.IsClosed {C0 C1 C2 : Type} (K : CochainComplex C0 C1 C2) (ω : C1) : Prop :=
  K.d1 ω = K.zero2

theorem cochain_exact_implies_closed {C0 C1 C2 : Type}
    (K : CochainComplex C0 C1 C2) (ω : C1) (hex : K.IsExact ω) : K.IsClosed ω := by
  match hex with
  | ⟨α, hα⟩ => rw [← hα]; exact K.nilpotent α

/-- **`nf.change.bqnf` (`BQNF`) & `nf.change.bqnf_fsp`**. -/
inductive ExtremumAction where | Repair | Recompute deriving DecidableEq, Repr

def routeExtremumDeletion (isCurrentExtremum : Bool) (cochain : Option (List Int)) : ExtremumAction :=
  match isCurrentExtremum with
  | false => .Repair
  | true =>
    match cochain with
    | none => .Recompute
    | some [] => .Recompute
    | some (_ :: _) => .Repair

theorem non_destructive_deletion_preserves_extremum (cochain : Option (List Int)) :
    routeExtremumDeletion false cochain = .Repair := rfl

theorem destructive_deletion_with_cochain_repairs (x : Int) (xs : List Int) :
    routeExtremumDeletion true (some (x :: xs)) = .Repair := rfl

theorem destructive_deletion_without_cochain_forces_recompute :
    routeExtremumDeletion true none = .Recompute := rfl

theorem destructive_deletion_with_exhausted_cochain_forces_recompute :
    routeExtremumDeletion true (some []) = .Recompute := rfl

def routeQuantileSketch (sketchPresent : Bool) (count : Nat) (absErr tol : ExactRat) : ExtremumAction :=
  if sketchPresent && decide (0 < count) && ExactRat.leB absErr tol then .Repair else .Recompute

theorem quantile_within_tolerance_repairs (count : Nat) (hpos : 0 < count)
    (absErr tol : ExactRat) (hle : ExactRat.le absErr tol) :
    routeQuantileSketch true count absErr tol = .Repair := by
  unfold routeQuantileSketch ExactRat.leB
  have h1 : decide (0 < count) = true := decide_eq_true hpos
  have h2 : decide (absErr.num * Int.ofNat tol.den ≤ tol.num * Int.ofNat absErr.den) = true :=
    decide_eq_true hle
  rw [h1, h2]
  rfl

theorem quantile_exceeding_tolerance_forces_recompute (sketchPresent : Bool) (count : Nat)
    (absErr tol : ExactRat) (hgt : ¬ ExactRat.le absErr tol) :
    routeQuantileSketch sketchPresent count absErr tol = .Recompute := by
  unfold routeQuantileSketch ExactRat.leB
  have h2 : decide (absErr.num * Int.ofNat tol.den ≤ tol.num * Int.ofNat absErr.den) = false :=
    decide_eq_false hgt
  cases sketchPresent <;> cases decide (0 < count) <;> rw [h2] <;> rfl

/-- **`nf.coda.gbqnf` (`GBQNF`)**. -/
def routeGBQNF {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (ω : C1) (alphaWitness : Option C0) : CanonicalTerminal :=
  if ω = K.zero1 then .Preserve
  else if K.d1 ω ≠ K.zero2 then .ClosureFailure
  else
    match alphaWitness with
    | some α => if K.d0 α = ω then .Repair else .Invalidate
    | none => .Escalate

theorem gbqnf_exact_witness_repairs {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (ω : C1) (α : C0)
    (hnz : ω ≠ K.zero1) (hex : K.d0 α = ω) :
    routeGBQNF K ω (some α) = .Repair := by
  unfold routeGBQNF
  have hclosed : K.d1 ω = K.zero2 := cochain_exact_implies_closed K ω ⟨α, hex⟩
  rw [if_neg hnz, if_neg (fun h => h hclosed), if_pos hex]

/-- **`nf.ai.ascnf` (`ASCNF`)**. -/
inductive RouteASCNF where
  | MergeConsensus | IsolateContradiction | Reevaluate | Serialize | EmitToAutoPCompiler | ClosureFailure
  deriving DecidableEq, Repr

def RouteASCNF.toCanonical : RouteASCNF → CanonicalTerminal
  | .MergeConsensus => .Preserve
  | .IsolateContradiction => .Quarantine
  | .Reevaluate => .Repair
  | .Serialize => .Serialize
  | .EmitToAutoPCompiler => .Lift
  | .ClosureFailure => .ClosureFailure

def routeASCNF {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (ω : C1) (alphaWitness : Option C0) : RouteASCNF :=
  if K.d1 ω ≠ K.zero2 then .ClosureFailure
  else
    match alphaWitness with
    | some α => if K.d0 α = ω then .MergeConsensus else .Reevaluate
    | none => .IsolateContradiction

/-- **`nf.mssn.bqnf` (`MSSN-BQNF`)**: Pinned K0 simplicial complex (4 vertices, 5 edges, 1 face). -/
def d1_K0 (b : Fin 5 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => -(b ⟨0, by omega⟩) - (b ⟨2, by omega⟩) - (b ⟨3, by omega⟩)
  | ⟨1, _⟩ =>  (b ⟨0, by omega⟩) - (b ⟨1, by omega⟩) - (b ⟨4, by omega⟩)
  | ⟨2, _⟩ =>  (b ⟨1, by omega⟩) + (b ⟨2, by omega⟩)
  | ⟨3, _⟩ =>  (b ⟨3, by omega⟩) + (b ⟨4, by omega⟩)

def d2_K0 (c : Int) : Fin 5 → Int
  | ⟨0, _⟩ =>  c
  | ⟨1, _⟩ =>  c
  | ⟨2, _⟩ => -c
  | ⟨3, _⟩ =>  0
  | ⟨4, _⟩ =>  0

/-- **Contract Proof Obligation (`mssn.bqnf.nilpotence`)**: `d1_K0 ∘ d2_K0 = 0` identically over Z. -/
theorem mssn_k0_nilpotence (c : Int) (v : Fin 4) : d1_K0 (d2_K0 c) v = 0 := by
  match v with
  | ⟨0, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨1, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨2, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨3, _⟩ => dsimp [d1_K0, d2_K0]; omega
  | ⟨n + 4, hi⟩ => exact False.elim (by omega)

/-- **`nf.change.rational_quotient` (`RATIONAL_QUOTIENT`)**. -/
structure RationalQuotientNormalizer (C0 C1 : Type) where
  sub : C1 → C1 → C1
  d0 : C0 → C1
  norm : C1 → C1
  gauge : C1 → C0
  isCanonicalRep : C1 → Prop
  soundness : ∀ c, sub c (norm c) = d0 (gauge c)
  repFixed : ∀ c, isCanonicalRep c → norm c = c
  normIsRep : ∀ c, isCanonicalRep (norm c)
  completeness : ∀ c1 c2, (∃ α, sub c1 c2 = d0 α) → norm c1 = norm c2

theorem rational_quotient_idempotent {C0 C1 : Type}
    (N : RationalQuotientNormalizer C0 C1) (c : C1) :
    N.norm (N.norm c) = N.norm c :=
  N.repFixed (N.norm c) (N.normIsRep c)

/-- **`nf.change.sign_switching` (`SIGN_SWITCHING`)**. -/
structure GraphEdge (V : Type) where
  u : V
  v : V
  deriving DecidableEq, Repr

def applySignSwitch {V : Type} (α : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) : Bool :=
  xor (s e) (xor (α e.u) (α e.v))

theorem sign_switch_involutive {V : Type} (α : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) :
    applySignSwitch α (applySignSwitch α s) e = s e := by
  unfold applySignSwitch
  cases s e <;> cases α e.u <;> cases α e.v <;> rfl

theorem sign_switch_compose {V : Type} (α β : V → Bool) (s : GraphEdge V → Bool) (e : GraphEdge V) :
    applySignSwitch α (applySignSwitch β s) e =
      applySignSwitch (fun v => xor (α v) (β v)) s e := by
  unfold applySignSwitch
  cases s e <;> cases α e.u <;> cases α e.v <;> cases β e.u <;> cases β e.v <;> rfl

/-- **`nf.cochain.dhnf` (`DHNF`) & `nf.ddc.hodge_canonical` (`HCNF`)**. -/
structure HodgeComplex (C0 C1 C2 : Type) where
  zero0 : C0
  zero1 : C1
  zero2 : C2
  add1 : C1 → C1 → C1
  neg1 : C1 → C1
  sub0 : C0 → C0 → C0
  sub2 : C2 → C2 → C2
  d0 : C0 → C1
  d1 : C1 → C2
  d0star : C1 → C0
  d1star : C2 → C1
  ip0 : C0 → C0 → Int
  ip1 : C1 → C1 → Int
  ip2 : C2 → C2 → Int
  add1_comm : ∀ x y, add1 x y = add1 y x
  add1_assoc : ∀ x y z, add1 (add1 x y) z = add1 x (add1 y z)
  add1_zero : ∀ x, add1 x zero1 = x
  add1_neg : ∀ x, add1 x (neg1 x) = zero1
  d0_sub : ∀ p1 p2, d0 (sub0 p1 p2) = add1 (d0 p1) (neg1 (d0 p2))
  d1star_sub : ∀ q1 q2, d1star (sub2 q1 q2) = add1 (d1star q1) (neg1 (d1star q2))
  ip1_symm : ∀ x y, ip1 x y = ip1 y x
  ip1_add_left : ∀ x y z, ip1 (add1 x y) z = ip1 x z + ip1 y z
  ip1_neg_left : ∀ x y, ip1 (neg1 x) y = -(ip1 x y)
  ip1_zero_left : ∀ y, ip1 zero1 y = 0
  ip1_posdef : ∀ x, ip1 x x = 0 → x = zero1
  ip0_zero_right : ∀ p, ip0 p zero0 = 0
  ip2_zero_right : ∀ q, ip2 q zero2 = 0
  adj_d0 : ∀ p v, ip1 (d0 p) v = ip0 p (d0star v)
  adj_d1 : ∀ q v, ip1 (d1star q) v = ip2 q (d1 v)
  nilpotent : ∀ p, d1 (d0 p) = zero2

def HodgeComplex.IsHarmonic {C0 C1 C2 : Type} (H : HodgeComplex C0 C1 C2) (h : C1) : Prop :=
  H.d1 h = H.zero2 ∧ H.d0star h = H.zero0

theorem hodge_exact_ortho_coexact {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (p : C0) (q : C2) :
    H.ip1 (H.d0 p) (H.d1star q) = 0 := by
  rw [H.ip1_symm, H.adj_d1, H.nilpotent, H.ip2_zero_right]

theorem hodge_exact_ortho_harmonic {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (p : C0) (h : C1) (hh : H.IsHarmonic h) :
    H.ip1 (H.d0 p) h = 0 := by
  rw [H.adj_d0, hh.2, H.ip0_zero_right]

theorem hodge_coexact_ortho_harmonic {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (q : C2) (h : C1) (hh : H.IsHarmonic h) :
    H.ip1 (H.d1star q) h = 0 := by
  rw [H.adj_d1, hh.1, H.ip2_zero_right]

private theorem hodge_sub_eq_zero_iff {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2) (x y : C1)
    (hsub : H.add1 x (H.neg1 y) = H.zero1) : x = y := by
  have h1 : H.add1 (H.add1 x (H.neg1 y)) y = H.add1 H.zero1 y := congrArg (fun z => H.add1 z y) hsub
  rw [H.add1_assoc, H.add1_comm (H.neg1 y) y, H.add1_neg, H.add1_zero] at h1
  rw [H.add1_comm H.zero1 y, H.add1_zero] at h1
  exact h1

/-- **DHNF Orthogonal Decomposition Uniqueness Theorem**. -/
theorem dhnf_decomposition_unique {C0 C1 C2 : Type}
    (H : HodgeComplex C0 C1 C2)
    (p1 p2 : C0) (h1 h2 : C1) (q1 q2 : C2)
    (hh1 : H.IsHarmonic h1) (hh2 : H.IsHarmonic h2)
    (heq : H.add1 (H.add1 (H.d0 p1) h1) (H.d1star q1) =
           H.add1 (H.add1 (H.d0 p2) h2) (H.d1star q2)) :
    H.d0 p1 = H.d0 p2 ∧ h1 = h2 ∧ H.d1star q1 = H.d1star q2 := by
  let e1 := H.d0 p1; let e2 := H.d0 p2
  let s1 := H.d1star q1; let s2 := H.d1star q2
  have hdot : ∀ w : C1,
      H.ip1 e1 w + H.ip1 h1 w + H.ip1 s1 w = H.ip1 e2 w + H.ip1 h2 w + H.ip1 s2 w := by
    intro w
    have h0 := congrArg (fun v => H.ip1 v w) heq
    rw [H.ip1_add_left, H.ip1_add_left, H.ip1_add_left, H.ip1_add_left] at h0
    exact h0
  have he : e1 = e2 := by
    let de := H.d0 (H.sub0 p1 p2)
    have hde_eq : de = H.add1 e1 (H.neg1 e2) := H.d0_sub p1 p2
    have hd := hdot de
    have hh1d : H.ip1 h1 de = 0 := by rw [H.ip1_symm]; exact hodge_exact_ortho_harmonic H _ h1 hh1
    have hh2d : H.ip1 h2 de = 0 := by rw [H.ip1_symm]; exact hodge_exact_ortho_harmonic H _ h2 hh2
    have hs1d : H.ip1 s1 de = 0 := by rw [H.ip1_symm]; exact hodge_exact_ortho_coexact H _ q1
    have hs2d : H.ip1 s2 de = 0 := by rw [H.ip1_symm]; exact hodge_exact_ortho_coexact H _ q2
    rw [hh1d, hh2d, hs1d, hs2d] at hd
    have hsplit : H.ip1 (H.add1 e1 (H.neg1 e2)) de = H.ip1 e1 de - H.ip1 e2 de := by
      rw [H.ip1_add_left, H.ip1_neg_left]; omega
    rw [← hde_eq] at hsplit
    have hnorm : H.ip1 de de = 0 := by omega
    exact hodge_sub_eq_zero_iff H e1 e2 (hde_eq.symm.trans (H.ip1_posdef de hnorm))
  have hs : s1 = s2 := by
    let ds := H.d1star (H.sub2 q1 q2)
    have hds_eq : ds = H.add1 s1 (H.neg1 s2) := H.d1star_sub q1 q2
    have hd := hdot ds
    have he1d : H.ip1 e1 ds = 0 := hodge_exact_ortho_coexact H p1 _
    have he2d : H.ip1 e2 ds = 0 := hodge_exact_ortho_coexact H p2 _
    have hh1d : H.ip1 h1 ds = 0 := by rw [H.ip1_symm]; exact hodge_coexact_ortho_harmonic H _ h1 hh1
    have hh2d : H.ip1 h2 ds = 0 := by rw [H.ip1_symm]; exact hodge_coexact_ortho_harmonic H _ h2 hh2
    rw [he1d, he2d, hh1d, hh2d] at hd
    have hsplit : H.ip1 (H.add1 s1 (H.neg1 s2)) ds = H.ip1 s1 ds - H.ip1 s2 ds := by
      rw [H.ip1_add_left, H.ip1_neg_left]; omega
    rw [← hds_eq] at hsplit
    have hnorm : H.ip1 ds ds = 0 := by omega
    exact hodge_sub_eq_zero_iff H s1 s2 (hds_eq.symm.trans (H.ip1_posdef ds hnorm))
  have hh : h1 = h2 := by
    have hsum : H.add1 (H.add1 e1 h1) s1 = H.add1 (H.add1 e1 h2) s1 := by
      change H.add1 (H.add1 (H.d0 p1) h1) (H.d1star q1) =
             H.add1 (H.add1 (H.d0 p1) h2) (H.d1star q1)
      rw [heq]; dsimp [e1, e2, s1, s2] at he hs; rw [he, hs]
    have h2' : H.add1 e1 h1 = H.add1 e1 h2 := by
      have hc := congrArg (fun z => H.add1 z (H.neg1 s1)) hsum
      rw [H.add1_assoc, H.add1_assoc, H.add1_neg, H.add1_zero, H.add1_zero] at hc
      exact hc
    have hc2 := congrArg (fun z => H.add1 z (H.neg1 e1)) h2'
    rw [H.add1_comm e1 h1, H.add1_comm e1 h2, H.add1_assoc, H.add1_assoc,
        H.add1_neg, H.add1_zero, H.add1_zero] at hc2
    exact hc2
  exact ⟨he, hh, hs⟩

/-- **`nf.coda.tsnf` (`TSNF`)**. -/
def isStrictlyAscending : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyAscending (b :: rest)

def snfDivisibilityChain : List Nat → Bool
  | [] => true
  | [_] => true
  | d1 :: d2 :: rest => decide (d1 ∣ d2) && snfDivisibilityChain (d2 :: rest)

def altSumNat : List Nat → Int
  | [] => 0
  | n :: rest => Int.ofNat n - altSumNat rest

def checkEulerPoincare (fVector bettiVector : List Nat) : Bool :=
  decide (altSumNat fVector = altSumNat bettiVector)

def triangleBoundaryOfBoundary (eval : Nat → Int) (a b c : Nat) : Int :=
  (eval c - eval b) - (eval c - eval a) + (eval b - eval a)

theorem tsnf_boundary_nilpotence_2simplex (eval : Nat → Int) (a b c : Nat) :
    triangleBoundaryOfBoundary eval a b c = 0 := by
  unfold triangleBoundaryOfBoundary
  omega


/-! ============================================================================
    SECTION 10: FSP & PHYSICS NORMAL FORMS
    (`BSS-NF`, `MIC-NF`, `BQNF-FSIGN`, `RBNF`, `BQNF-REGGE`, `CDT-FSIGN-NF`)
    ============================================================================ -/

structure SignedEdge (V : Type) where
  src : V
  dst : V
  bit : Bool
  deriving DecidableEq, Repr

def SatisfiesGauge {V : Type} (α : V → Bool) (edges : List (SignedEdge V)) : Prop :=
  ∀ e, memP e edges → xor (α e.src) (α e.dst) = e.bit

def IsWalk {V : Type} : V → V → List (SignedEdge V) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.src = u ∧ IsWalk e.dst v rest

def walkHolonomy {V : Type} : List (SignedEdge V) → Bool
  | [] => false
  | e :: rest => xor e.bit (walkHolonomy rest)

theorem bssnf_walk_holonomy {V : Type} (α : V → Bool) :
    ∀ (u v : V) (es : List (SignedEdge V)),
      IsWalk u v es → SatisfiesGauge α es →
      walkHolonomy es = xor (α u) (α v)
  | u, v, [], hwalk, _ => by
    rw [hwalk]; unfold walkHolonomy; cases α v <;> rfl
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hgauge => by
    have he : xor (α e.src) (α e.dst) = e.bit := hgauge e (Or.inl rfl)
    have hsub : SatisfiesGauge α rest := fun e' hm => hgauge e' (Or.inr hm)
    have ih := bssnf_walk_holonomy α e.dst v rest hrest hsub
    unfold walkHolonomy
    rw [ih, ← he, hsrc]
    cases α u <;> cases α e.dst <;> cases α v <;> rfl

/-- **BSS-NF Cycle Holonomy Obstruction Theorem**. -/
theorem bssnf_odd_cycle_obstruction {V : Type} (v0 : V) (C : List (SignedEdge V))
    (hcycle : IsWalk v0 v0 C) (hodd : walkHolonomy C = true) :
    ¬ ∃ α : V → Bool, SatisfiesGauge α C := by
  intro ⟨α, hgauge⟩
  have heven := bssnf_walk_holonomy α v0 v0 C hcycle hgauge
  rw [hodd] at heven
  cases h : α v0 <;> rw [h] at heven <;> exact Bool.noConfusion heven

/-- **`nf.fsp.micnf` (`MIC-NF`)**. -/
def signedVal (w : Nat) (s : Bool) : Int :=
  match s with
  | true => Int.ofNat w
  | false => -(Int.ofNat w)

def sumSigned {α : Type} (w : α → Nat) (s : α → Bool) : List α → Int
  | [] => 0
  | x :: xs => signedVal (w x) (s x) + sumSigned w s xs

def sumPosWeights {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumPosWeights w xs

theorem sumSigned_append {α : Type} (w : α → Nat) (s : α → Bool) :
    ∀ xs ys : List α, sumSigned w s (xs ++ ys) = sumSigned w s xs + sumSigned w s ys
  | [], ys => by dsimp [sumSigned]; omega
  | x :: xs, ys => by dsimp [sumSigned]; rw [sumSigned_append w s xs ys]; omega

def flattenPairs {α : Type} : List (α × α) → List α
  | [] => []
  | (x, y) :: rest => x :: y :: flattenPairs rest

structure MeronInvolutionWitness (α : Type) where
  weight : α → Nat
  sign : α → Bool
  xi : α → α
  paired : List (α × α)
  survivors : List α
  weightPos : ∀ x, 0 < weight x
  pairMatchesXi : ∀ p, memP p paired → p.2 = xi p.1
  involutive : ∀ p, memP p paired → xi (xi p.1) = p.1
  fixedPointFree : ∀ p, memP p paired → xi p.1 ≠ p.1
  signReversing : ∀ p, memP p paired → sign (xi p.1) = !(sign p.1)
  weightPreserving : ∀ p, memP p paired → weight (xi p.1) = weight p.1
  survivorsPositive : ∀ y, memP y survivors → sign y = true
  survivorsNonEmpty : ∃ y, memP y survivors

theorem micnf_paired_cancels {α : Type} (M : MeronInvolutionWitness α) :
    ∀ ps : List (α × α),
      (∀ p, memP p ps → memP p M.paired) →
      sumSigned M.weight M.sign (flattenPairs ps) = 0
  | [], _ => rfl
  | (x, y) :: rest, hsub => by
    have hp : memP (x, y) M.paired := hsub (x, y) (Or.inl rfl)
    have hy : y = M.xi x := M.pairMatchesXi (x, y) hp
    have hs : M.sign (M.xi x) = !(M.sign x) := M.signReversing (x, y) hp
    have hw : M.weight (M.xi x) = M.weight x := M.weightPreserving (x, y) hp
    have hrest := micnf_paired_cancels M rest (fun p hm => hsub p (Or.inr hm))
    dsimp [flattenPairs, sumSigned]
    rw [hrest, hy, hs, hw]
    cases M.sign x <;> dsimp [signedVal] <;> omega

theorem micnf_survivor_sum_eq {α : Type} (M : MeronInvolutionWitness α) :
    ∀ ys : List α, (∀ y, memP y ys → M.sign y = true) →
      sumSigned M.weight M.sign ys = Int.ofNat (sumPosWeights M.weight ys)
  | [], _ => rfl
  | y :: ys, hpos => by
    have hy : M.sign y = true := hpos y (Or.inl rfl)
    have ih := micnf_survivor_sum_eq M ys (fun z hz => hpos z (Or.inr hz))
    dsimp [sumSigned, sumPosWeights]
    rw [hy, ih]
    dsimp [signedVal]
    omega

/-- **MIC-NF Reconstruction & Strict Positivity Theorem**. -/
theorem micnf_partition_sum_positive {α : Type} (M : MeronInvolutionWitness α) :
    sumSigned M.weight M.sign (flattenPairs M.paired ++ M.survivors) =
      Int.ofNat (sumPosWeights M.weight M.survivors) ∧
    0 < sumPosWeights M.weight M.survivors := by
  constructor
  · rw [sumSigned_append, micnf_paired_cancels M M.paired (fun _ h => h),
        micnf_survivor_sum_eq M M.survivors M.survivorsPositive]
    omega
  · match M.survivorsNonEmpty with
    | ⟨y0, hy0⟩ =>
      have hpos : ∀ ys : List α, memP y0 ys → 0 < sumPosWeights M.weight ys := by
        intro ys
        induction ys with
        | nil => intro h; exact False.elim h
        | cons z zs ih =>
          intro h
          dsimp [sumPosWeights]
          cases h with
          | inl _ => have hz := M.weightPos z; omega
          | inr hmem => have hzs := ih hmem; omega
      exact hpos M.survivors hy0

inductive RouteBQNFFSign where
  | StoquasticPositivityPreserved
  | InvolutionCancellationPreserved
  | DeterminantalPositivityPreserved
  | AlternatingGaugeObstruction
  | IntegratedPathGapObstruction
  | UnsupportedProposal
  | Refuse
  deriving DecidableEq, Repr

def RouteBQNFFSign.toCanonical : RouteBQNFFSign → CanonicalTerminal
  | .StoquasticPositivityPreserved => .Preserve
  | .InvolutionCancellationPreserved => .Preserve
  | .DeterminantalPositivityPreserved => .Preserve
  | .AlternatingGaugeObstruction => .Invalidate
  | .IntegratedPathGapObstruction => .Invalidate
  | .UnsupportedProposal => .Unsupported
  | .Refuse => .Refuse

structure ReggeBianchiTensor (Idx : Type) where
  R : Idx → Idx → Idx → Idx → Int
  antisym12 : ∀ a b m n, R a b m n = -(R b a m n)
  antisym34 : ∀ a b m n, R a b m n = -(R a b n m)
  firstBianchi : ∀ a b m n, R a b m n + R b m a n + R m a b n = 0
  secondBianchiClosure : Int
  einsteinVacuumResidual : Int

def routeRBNF {Idx : Type} (T : ReggeBianchiTensor Idx) : CanonicalTerminal :=
  if T.secondBianchiClosure ≠ 0 then .Reject
  else if T.einsteinVacuumResidual ≠ 0 then .Reject
  else .Preserve

def routeBQNFRegge {C0 C1 C2 : Type} [DecidableEq C1] [DecidableEq C2]
    (K : CochainComplex C0 C1 C2) (deficitVar : C1) (edgePotential : Option C0) : CanonicalTerminal :=
  if deficitVar = K.zero1 then .Preserve
  else if K.d1 deficitVar ≠ K.zero2 then .Refuse
  else
    match edgePotential with
    | some α => if K.d0 α = deficitVar then .Repair else .Recompute
    | none => .Recompute

structure CDTFermionSignPacket where
  diracAntiHermitian : Bool
  exactInvolutionValid : Bool
  phi1 : ExactRat
  normC1 : ExactRat
  avgSign : ExactRat

def checkCDTQuotientBound (p : CDTFermionSignPacket) : Bool :=
  ExactRat.leB (ExactRat.sub p.normC1 p.phi1)
    ⟨p.avgSign.num * p.normC1.num, p.avgSign.den * p.normC1.den,
     Nat.mul_pos p.avgSign.denPos p.normC1.denPos⟩


/-! ============================================================================
    SECTION 11: CODA, PFP, COMPILATION, REPRESENTATION & RUNTIME
    (`PFNF`, `EQNF`, `CODA-MUR`, `CpNF`, `TBNF`, `DBCNF`, `MSSNF`, `ZFNF`, `ASRF`/`ACNF`)
    ============================================================================ -/

structure ProposalFidelity (Base PropState : Type) where
  u : Base → PropState
  r : PropState → Base
  retraction : ∀ b : Base, r (u b) = b
  phi1Base : ExactRat
  phi1Prop : ExactRat
  budget : ExactRat
  defectBounded : ExactRat.le phi1Prop (ExactRat.add phi1Base budget)
  authorityEffect : AuthorityEffect := .None

theorem pfnf_preserves_base_identity {Base PropState : Type}
    (P : ProposalFidelity Base PropState) (b : Base) :
    P.r (P.u b) = b := P.retraction b

structure ClaimHygieneQuad where
  whatItSupports : String
  whatItDoesNotSupport : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  authorityEffect : AuthorityEffect := .None
  tiedMinimaRetained : Bool

def hypeVerbs : List String :=
  ["proves", "guarantees", "fundamentally", "universal", "flawless", "weaponized"]

theorem eqnf_universal_factor_unique {A Q B : Type}
    (π : A → Q) (hsurj : ∀ q : Q, ∃ a : A, π a = q)
    (f : A → B) (fbar1 fbar2 : Q → B)
    (h1 : ∀ a, fbar1 (π a) = f a)
    (h2 : ∀ a, fbar2 (π a) = f a) :
    ∀ q : Q, fbar1 q = fbar2 q := by
  intro q
  match hsurj q with
  | ⟨a, ha⟩ => rw [← ha, h1 a, h2 a]

inductive RouteCodaMur where
  | TransportOk
  | DegradedTransportWithLoss
  | AuthorityLaundering
  | LossLedgerMissing
  | TransportViolation
  | Unsupported
  deriving DecidableEq, Repr

def RouteCodaMur.toCanonical : RouteCodaMur → CanonicalTerminal
  | .TransportOk => .Preserve
  | .DegradedTransportWithLoss => .Quarantine
  | .AuthorityLaundering => .Refuse
  | .LossLedgerMissing => .Refuse
  | .TransportViolation => .Reject
  | .Unsupported => .Unsupported

structure CodaMurPacket where
  commutationVerified : Bool
  targetVerifierExecuted : Bool
  distinctionsErased : Bool
  lossLedgerPresent : Bool

def routeCodaMur (p : CodaMurPacket) : RouteCodaMur :=
  if !p.targetVerifierExecuted then .AuthorityLaundering
  else if !p.commutationVerified then .TransportViolation
  else if p.distinctionsErased && !p.lossLedgerPresent then .LossLedgerMissing
  else if p.distinctionsErased then .DegradedTransportWithLoss
  else .TransportOk

theorem coda_mur_refuses_unledgered_loss (p : CodaMurPacket)
    (hv : p.targetVerifierExecuted = true)
    (hc : p.commutationVerified = true)
    (he : p.distinctionsErased = true)
    (hl : p.lossLedgerPresent = false) :
    routeCodaMur p = .LossLedgerMissing := by
  unfold routeCodaMur; rw [hv, hc, he, hl]; rfl

theorem coda_mur_refuses_bypassed_verifier (p : CodaMurPacket)
    (hv : p.targetVerifierExecuted = false) :
    routeCodaMur p = .AuthorityLaundering := by
  unfold routeCodaMur; rw [hv]; rfl

structure CompileStep where
  sourceRegime : String
  targetRegime : String
  descentWitnessed : Bool
  erasedDistinctions : List String
  lossLedgerAttached : Bool

def is_cpnf_compliant (chain : List CompileStep) : Bool :=
  allB (fun s =>
    s.descentWitnessed &&
    (match s.erasedDistinctions with | [] => true | _ :: _ => s.lossLedgerAttached)) chain

def tbnfAlphabet : List Char :=
  ['a','b','c','d','e','f','g','h','i','j','k','l','m',
   'n','o','p','q','r','s','t','u','v','w','x','y','z',
   '0','1','2','3','4','5','6','7','8','9','<','>']

theorem tbnf_alphabet_size_38 : tbnfAlphabet.length = 38 := rfl

def isTBNFChar (c : Char) : Bool := memB c tbnfAlphabet

def isBalancedAngle : List Char → Nat → Bool
  | [], 0 => true
  | [], _ + 1 => false
  | '<' :: cs, d => isBalancedAngle cs (d + 1)
  | '>' :: _, 0 => false
  | '>' :: cs, d + 1 => isBalancedAngle cs d
  | _ :: cs, d => isBalancedAngle cs d

def is_tbnf_chars_compliant (cs : List Char) : Bool :=
  allB isTBNFChar cs && isBalancedAngle cs 0

def rotateOnce {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

def rotateN {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs => rotateN n (rotateOnce xs)

def lexLeBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then lexLeBool as bs else (!a && b)

def dbcnfMinAux (cur best : List Bool) : Nat → List Bool
  | 0 => best
  | n + 1 =>
    let next := rotateOnce cur
    let best' := if lexLeBool next best then next else best
    dbcnfMinAux next best' n

def dbcnfNormalize (xs : List Bool) : List Bool :=
  dbcnfMinAux xs xs xs.length

inductive RouteMSSNF where
  | AcceptMSSN | RejectSmuggledContainer | RejectUndeclaredTerminal
  | RejectParseFailure | RejectBudgetOverflow | RejectDiagonalSelfLoop
  | RejectUncertifiedLift | EscalateToSemanticEvaluator
  deriving DecidableEq, Repr

def RouteMSSNF.toCanonical : RouteMSSNF → CanonicalTerminal
  | .AcceptMSSN => .Preserve
  | .RejectSmuggledContainer => .Refuse
  | .RejectUndeclaredTerminal => .Reject
  | .RejectParseFailure => .Reject
  | .RejectBudgetOverflow => .BudgetUnknown
  | .RejectDiagonalSelfLoop => .Reject
  | .RejectUncertifiedLift => .Refuse
  | .EscalateToSemanticEvaluator => .Escalate

def mssnActiveAlphabet (level : Int) : List Char :=
  if level < 0 then []
  else tbnfAlphabet.take level.toNat

def routeMSSNFChars (level : Int) (wire : Option (List Char)) (nodes depth : Nat)
    (retractionOk : Bool) : RouteMSSNF :=
  if level = -1 then
    match wire with
    | some _ => .RejectSmuggledContainer
    | none => .AcceptMSSN
  else
    match wire with
    | none => .RejectParseFailure
    | some cs =>
      if decide (cs.length > 65536) || decide (nodes > 4096) || decide (depth > 32) then
        .RejectBudgetOverflow
      else if !(allB (fun c => memB c (mssnActiveAlphabet level)) cs) then
        .RejectUndeclaredTerminal
      else if !retractionOk then .RejectUncertifiedLift
      else .AcceptMSSN

theorem mssn_level_neg1_refuses_empty_string :
    routeMSSNFChars (-1) (some []) 0 0 true = .RejectSmuggledContainer := rfl

structure ZFNFWitness where
  primal : ExactRat
  dual : ExactRat
  gapZero : ExactRat.equiv primal dual

inductive RouteASRF where | Accept | SelfReferenceRefusal deriving DecidableEq, Repr

def RouteASRF.toCanonical : RouteASRF → CanonicalTerminal
  | .Accept => .Preserve
  | .SelfReferenceRefusal => .Refuse

def reachableB {Node : Type} [DecidableEq Node]
    (edges : List (Node × Node)) : Nat → List Node → Node → Bool
  | 0, frontier, target => memB target frontier
  | fuel + 1, frontier, target =>
    if memB target frontier then true
    else
      let next := frontier ++ (edges.filter (fun e => memB e.1 frontier)).map Prod.snd
      reachableB edges fuel next target

def routeASRF {Hash : Type} [DecidableEq Hash]
    (caller target : Hash) (callGraph : List (Hash × Hash)) : RouteASRF :=
  if caller = target then .SelfReferenceRefusal
  else if reachableB callGraph callGraph.length [target] caller then .SelfReferenceRefusal
  else .Accept

theorem asrf_refuses_self_cert {Hash : Type} [DecidableEq Hash]
    (h : Hash) (g : List (Hash × Hash)) :
    routeASRF h h g = .SelfReferenceRefusal := by
  unfold routeASRF
  rw [if_pos rfl]


/-! ============================================================================
    SECTION 12: DDC OPERATIONAL NORMAL FORMS (8 RUNES + ALL 8 CONTRACTS)
    (`HCNF`, `TMNF`, `CBNF`, `LLNF`, `RRNF`, `TPNF`, `LNLF`, `DWNF`)
    ============================================================================ -/

inductive DDCRune where
  | I | E | R | Lambda | D | M | C | T
  deriving DecidableEq, Repr

structure MerkleTapeEntry (Digest : Type) where
  stepIndex : Nat
  rune : DDCRune
  prevHash : Digest
  currHash : Digest
  receiptDigest : Digest

def is_tmnf_compliant {Digest : Type} [DecidableEq Digest]
    (combine : Digest → Digest → Digest) : List (MerkleTapeEntry Digest) → Bool
  | [] => false
  | [e] => decide (e.currHash = combine e.prevHash e.receiptDigest)
  | e1 :: e2 :: rest =>
    decide (e1.currHash = combine e1.prevHash e1.receiptDigest) &&
    decide (e2.stepIndex = e1.stepIndex + 1) &&
    decide (e2.prevHash = e1.currHash) &&
    is_tmnf_compliant combine (e2 :: rest)

structure ContextBoundaryPacket (Edge : Type) where
  interiorEdges : List Edge
  boundaryEdges : List Edge
  phi1Before : ExactRat
  phi1After : ExactRat
  gamma2Before : ExactRat
  gamma2After : ExactRat

def is_cbnf_compliant {Edge : Type} [DecidableEq Edge] (p : ContextBoundaryPacket Edge) : Bool :=
  allB (fun e => !(memB e p.boundaryEdges)) p.interiorEdges &&
  ExactRat.leB p.phi1Before p.phi1After &&
  ExactRat.leB p.gamma2Before p.gamma2After

structure ScaleDescentLedger where
  initialDim : Nat
  targetDim : Nat
  projected : List ExactRat
  droppedTail : List ExactRat
  lossScalar : ExactRat

def is_llnf_compliant (l : ScaleDescentLedger) : Bool :=
  decide (l.targetDim ≤ l.initialDim) &&
  decide (l.projected.length = l.targetDim) &&
  decide (l.droppedTail.length = l.initialDim - l.targetDim) &&
  ExactRat.equivB l.lossScalar (ExactRat.l1Norm l.droppedTail)

theorem llnf_concat_reconstructs_length (l : ScaleDescentLedger)
    (h1 : l.targetDim ≤ l.initialDim)
    (h2 : l.projected.length = l.targetDim)
    (h3 : l.droppedTail.length = l.initialDim - l.targetDim) :
    (l.projected ++ l.droppedTail).length = l.initialDim := by
  rw [List.length_append, h2, h3]
  omega

inductive RefusalCode where
  | PreconditionViolated | BudgetExhausted | NonCurlFree | UnlicensedLift
  | UnbookedDescent | ScopeLaundering | PostTerminalMutation
  deriving DecidableEq, Repr

structure RefusalReceipt (Digest : Type) where
  reason : RefusalCode
  beforeDigest : Digest
  afterDigest : Digest
  permittedNext : List DDCRune

def isPermittedAfterRefusal (r : DDCRune) : Bool :=
  match r with | .C | .Lambda | .T => true | _ => false

def is_rrnf_compliant {Digest : Type} [DecidableEq Digest] (rec : RefusalReceipt Digest) : Bool :=
  decide (rec.beforeDigest = rec.afterDigest) &&
  allB isPermittedAfterRefusal rec.permittedNext

inductive DiagnosticClass where | Exact | ClosedResidual | OpenObstruction | DetectorInadequate
  deriving DecidableEq, Repr

inductive ExtensionStatus where | Base | Lifted | Descended | Halted
  deriving DecidableEq, Repr

structure TerminalPartition where
  diagnostic : DiagnosticClass
  routing : CanonicalTerminal
  extStatus : ExtensionStatus
  authority : AuthorityEffect := .None
  canContinue : Bool
  postTerminalEntries : Nat

def is_tpnf_compliant (t : TerminalPartition) : Bool :=
  (!t.canContinue) && decide (t.postTerminalEntries = 0)

structure LiftStep (State : Type) where
  before : State
  after : State

def isChainedLedger {State : Type} [DecidableEq State] : List (LiftStep State) → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest => decide (s1.after = s2.before) && isChainedLedger (s2 :: rest)

def isAuthorizedLiftTrigger (d : DiagnosticClass) : Bool :=
  match d with | .ClosedResidual | .DetectorInadequate => true | _ => false

structure DualWitnessPacket where
  primalPhi1 : ExactRat
  dualFlowObjective : ExactRat
  flowFeasible : Bool
  candA_phi1 : ExactRat
  candA_gamma2 : ExactRat
  candB_phi1 : ExactRat
  candB_gamma2 : ExactRat

def xiTiePreconditionSatisfied (p : DualWitnessPacket) : Bool :=
  ExactRat.equivB p.candA_phi1 p.candB_phi1 &&
  ExactRat.equivB p.candA_gamma2 p.candB_gamma2

def is_dwnf_compliant (p : DualWitnessPacket) : Bool :=
  p.flowFeasible && ExactRat.equivB p.primalPhi1 p.dualFlowObjective


/-! ============================================================================
    SECTION 13: DERIVATION & ONTOLOGY NORMAL FORMS (ALL 11 CONTRACTS)
    (`PDNF`, `APNF`, `OBNF`, `AONF`, `RPNF`, `SCNF`, `IGNF`, `IRNF`, `LSNF`, `SERNF`, `AINF`)
    ============================================================================ -/

structure PrimitiveDiff (α : Type) where
  witnessCount : α → α → Nat
  irrefl : ∀ x, witnessCount x x = 0

def PrimitiveDiff.diff {α : Type} (D : PrimitiveDiff α) (x y : α) : Prop :=
  0 < D.witnessCount x y

theorem pdnf_irreflexivity_forces_distinctness {α : Type}
    (D : PrimitiveDiff α) {x y : α} (h : D.diff x y) : x ≠ y := by
  intro heq
  rw [heq] at h
  have hz := D.irrefl y
  unfold PrimitiveDiff.diff at h
  omega

theorem pdnf_no_witness_on_subsingleton {α : Type}
    (D : PrimitiveDiff α) (hsub : ∀ x y : α, x = y) :
    ¬ ∃ x y : α, D.diff x y := by
  intro ⟨x, y, hd⟩
  exact pdnf_irreflexivity_forces_distinctness D hd (hsub x y)

structure ConstructiveApartness (α : Type) where
  apart : α → α → Prop
  irrefl : ∀ x, ¬ apart x x
  symm : ∀ x y, apart x y → apart y x
  cotrans : ∀ x y z, apart x y → apart x z ∨ apart z y

def ConstructiveApartness.indist {α : Type} (A : ConstructiveApartness α) (x y : α) : Prop :=
  ¬ A.apart x y

theorem apnf_indist_is_equivalence {α : Type} (A : ConstructiveApartness α) :
    (∀ x, A.indist x x) ∧
    (∀ x y, A.indist x y → A.indist y x) ∧
    (∀ x y z, A.indist x y → A.indist y z → A.indist x z) := by
  refine ⟨A.irrefl, ?_, ?_⟩
  · intro x y hxy hyx
    exact hxy (A.symm y x hyx)
  · intro x y z hxy hyz hxz
    cases A.cotrans x z y hxz with
    | inl h1 => exact hxy h1
    | inr h2 => exact hyz h2

structure CollisionWitness {A B : Type} (f : A → B) where
  x : A
  y : A
  distinct : x ≠ y
  collides : f x = f y

inductive RouteOBNF where
  | AcceptAdmissibleCollision | PromoteToObstruction
  | RejectUnrelativizedObstruction | RequireProtectedLawDeclaration
  deriving DecidableEq, Repr

def routeOBNF (lawDeclared : Bool) (lawSurvivesPushforward : Bool) : RouteOBNF :=
  if !lawDeclared then .RequireProtectedLawDeclaration
  else if lawSurvivesPushforward then .AcceptAdmissibleCollision
  else .PromoteToObstruction

structure ActiveObstructionMenu where
  retained : Bool
  observerZero : Bool
  guarded : Bool
  repairArmNonEmpty : Bool
  sameLevelExhausted : Bool
  extensionArmNonEmpty : Bool
  tieBreakerDeclared : Bool

inductive RouteAONF where | Repair | Extend | Tie | Silent | Refuse | Terminal | Escalate
  deriving DecidableEq, Repr

def routeAONF (m : ActiveObstructionMenu) : RouteAONF :=
  if !(m.retained && m.observerZero && m.guarded) then .Silent
  else if m.repairArmNonEmpty && m.extensionArmNonEmpty && !m.tieBreakerDeclared then .Tie
  else if m.repairArmNonEmpty then .Repair
  else if m.sameLevelExhausted && m.extensionArmNonEmpty then .Extend
  else .Refuse

inductive AdmissionEvent (Datum : Type) where
  | presentation : Datum → AdmissionEvent Datum
  | admission : Datum → AdmissionEvent Datum
  deriving DecidableEq, Repr

def foldRegimeStep {Datum : Type} [DecidableEq Datum]
    (regime : List Datum) : AdmissionEvent Datum → List Datum
  | .presentation _ => regime
  | .admission d => if memB d regime then regime else d :: regime

def foldRegime {Datum : Type} [DecidableEq Datum]
    (history : List (AdmissionEvent Datum)) : List Datum :=
  history.foldl foldRegimeStep []

theorem rpnf_presentation_leaves_regime_unchanged {Datum : Type} [DecidableEq Datum]
    (regime : List Datum) (d : Datum) :
    foldRegimeStep regime (.presentation d) = regime := rfl

inductive RouteSCNF where
  | AcceptUniqueMinimizer | RecordTie | RequireMeasureDeclaration | RejectUnmeasuredMinimum | Escalate
  deriving DecidableEq, Repr

def routeSCNF (measureDeclared : Bool) (minimizerClassCount : Nat) : RouteSCNF :=
  if !measureDeclared then .RequireMeasureDeclaration
  else if minimizerClassCount = 1 then .AcceptUniqueMinimizer
  else if minimizerClassCount > 1 then .RecordTie
  else .Escalate

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def checkOrbitStabilizer (n orbitSize autSize : Nat) : Bool :=
  decide (orbitSize * autSize = natFact n)

structure PositiveWeightProfile (n : Nat) where
  w : Fin n → Nat
  total : Nat
  totalPos : 0 < total

def sameRay {n : Nat} (p q : PositiveWeightProfile n) : Prop :=
  ∀ i : Fin n, p.w i * q.total = q.w i * p.total

theorem irnf_sameRay_refl {n : Nat} (p : PositiveWeightProfile n) : sameRay p p :=
  fun _ => rfl

theorem irnf_sameRay_symm {n : Nat} {p q : PositiveWeightProfile n}
    (h : sameRay p q) : sameRay q p :=
  fun i => (h i).symm

theorem irnf_sameRay_trans {n : Nat} {p q r : PositiveWeightProfile n}
    (h1 : sameRay p q) (h2 : sameRay q r) : sameRay p r := by
  intro i
  have hmul : q.total * (p.w i * r.total) = q.total * (r.w i * p.total) := by
    calc
      q.total * (p.w i * r.total)
          = (p.w i * q.total) * r.total := by rw [← Nat.mul_assoc, Nat.mul_comm q.total (p.w i)]
      _   = (q.w i * p.total) * r.total := by rw [h1 i]
      _   = (q.w i * r.total) * p.total := by rw [Nat.mul_assoc, Nat.mul_comm p.total r.total, ← Nat.mul_assoc]
      _   = (r.w i * q.total) * p.total := by rw [h2 i]
      _   = q.total * (r.w i * p.total) := by rw [Nat.mul_comm (r.w i) q.total, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left q.totalPos hmul

def isLawfulParentPolicy (depth : Nat) (parent : Nat → Nat) : Prop :=
  ∀ k, k ≤ depth → parent (k + 1) ≤ k

structure SplitRetraction (Base Ext : Type) where
  u : Base → Ext
  r : Ext → Base
  retraction : ∀ x : Base, r (u x) = x

structure AdjunctionWitness (C D : Type) where
  F : C → D
  U : D → C
  eta : ∀ x : C, x → U (F x)
  eps : ∀ y : D, F (U y) → y
  F_map : ∀ {x1 x2 : C}, (x1 → x2) → (F x1 → F x2)
  U_map : ∀ {y1 y2 : D}, (y1 → y2) → (U y1 → U y2)
  triangle_right : ∀ (y : D) (z : U y), U_map (eps y) (eta (U y) z) = z
  triangle_left : ∀ (x : C) (z : F x), eps (F x) (F_map (eta x) z) = z


/-! ============================================================================
    SECTION 14: EPISTEMIC, SECURITY, EVIDENCE, MOTION, LOGIC & EXPERIMENTAL
    ============================================================================ -/

structure AuthorityGatePacket where
  available : Bool
  valid : Bool
  certified : Bool
  authorized : Bool
  actionableClaimed : Bool

def routeANF (g : AuthorityGatePacket) : CanonicalTerminal :=
  if g.actionableClaimed && !g.authorized then .Refuse
  else if g.actionableClaimed && g.authorized then .Preserve
  else if g.authorized then .Preserve
  else if g.certified then .Escalate
  else if g.valid then .Preserve
  else .Abstain

structure ContextPacket where
  policySealed : Bool
  allRetrievalSourced : Bool
  layersMerged : Bool
  lossLedgerPresent : Bool

def routeCNF (p : ContextPacket) : CanonicalTerminal :=
  if !p.policySealed then .Reject
  else if !p.allRetrievalSourced then .Refuse
  else if p.layersMerged && !p.lossLedgerPresent then .Reject
  else if p.layersMerged then .Repair
  else .Preserve

structure EndogenousFidelity (World Support Out Base Ext : Type) where
  support : World → Support
  eval : World → Out
  noOutside : ∀ w1 w2, support w1 = support w2 → eval w1 = eval w2
  retraction : SplitRetraction Base Ext

structure SecurityEnvelope where
  outerDialectTag : String
  innerDialectTags : List String
  boundaryFenceIntact : Bool

def is_security_efnf_compliant (e : SecurityEnvelope) : Bool :=
  e.boundaryFenceIntact && !(e.outerDialectTag.isEmpty) &&
  allB (fun t => !(decide (t = e.outerDialectTag))) e.innerDialectTags

structure EpistemicClaimPacket where
  whatIsKnown : String
  byWhom : String
  asOfWhen : Nat
  underAuthority : AuthorityEffect := .None
  uncertainty : ExactRat
  challengeTerminal : CanonicalTerminal

def routeFNF (readTsPresent : Bool) (replicaLag cacheAge sla : Nat) : CanonicalTerminal :=
  if !readTsPresent then .Refuse
  else if replicaLag > sla then .Invalidate
  else if cacheAge > sla then .Escalate
  else .Preserve

structure LocationPacket where
  logicalId : String
  placements : List String
  epochPresent : Bool
  divergentReplicas : Bool

def routeLNF (p : LocationPacket) : CanonicalTerminal :=
  if !p.epochPresent then .Refuse
  else if p.placements.isEmpty then .BudgetUnknown
  else if p.divergentReplicas then .Escalate
  else .Preserve

inductive ProvenanceOrigin where | endogenousGenesis | externalRealization
  deriving DecidableEq, Repr

def routeNARNF (generators : List ProvenanceOrigin) (hasReverseArrow : Bool) : CanonicalTerminal :=
  if hasReverseArrow then .Refuse
  else if allB (fun o => decide (o = .endogenousGenesis)) generators then .Preserve
  else .Reject

structure ObserverClaimPacket where
  observerId : String
  visibilityDeclared : Bool
  crossesObservers : Bool
  comparisonWitnessPresent : Bool

def routeObsNF (p : ObserverClaimPacket) : CanonicalTerminal :=
  if p.observerId.isEmpty || !p.visibilityDeclared then .Refuse
  else if p.crossesObservers && !p.comparisonWitnessPresent then .Quarantine
  else .Preserve

structure OrchestrationPacket where
  initiator : String
  tool : String
  delegationSealed : Bool
  delegationExpired : Bool
  rollbackDeclared : Bool

def routeONF (p : OrchestrationPacket) : CanonicalTerminal :=
  if p.initiator.isEmpty || p.tool.isEmpty || !p.delegationSealed || !p.rollbackDeclared then .Refuse
  else if p.delegationExpired then .Refuse
  else .Preserve

structure ProvenancePacket where
  sourceFactIds : List String
  nonReplayableSteps : List String
  uncertaintyDeclared : Bool

def routePvNF (p : ProvenancePacket) : CanonicalTerminal :=
  if p.sourceFactIds.isEmpty then .Reject
  else if !p.uncertaintyDeclared then .Refuse
  else if !(p.nonReplayableSteps.isEmpty) then .Escalate
  else .Preserve

def routeRNF (frontierDeclared : Bool) (divergence budget : Nat) (commutes : Bool) : CanonicalTerminal :=
  if !frontierDeclared then .Refuse
  else if !commutes then .Serialize
  else if divergence > budget then .Escalate
  else if divergence > 0 then .Repair
  else .Preserve

structure StripePacket where
  shardsDeclared : Bool
  parityValid : Bool
  keysPresent : Bool
  degraded : Bool

def routeSnNF (p : StripePacket) : CanonicalTerminal :=
  if !p.shardsDeclared then .BudgetUnknown
  else if !p.keysPresent then .BudgetUnknown
  else if !p.parityValid then .Reject
  else if p.degraded then .Escalate
  else .Preserve

inductive RouteStNF where
  | Accept | Stale | CausalGap | AuthorityUnknown | ConfidenceBelowThreshold | Refuse
  deriving DecidableEq, Repr

def RouteStNF.toCanonical : RouteStNF → CanonicalTerminal
  | .Accept => .Escalate
  | .Stale => .Escalate
  | .CausalGap => .Escalate
  | .AuthorityUnknown => .BudgetUnknown
  | .ConfidenceBelowThreshold => .Refuse
  | .Refuse => .Refuse

structure StateClaimPacket where
  versionPresent : Bool
  causalContextPresent : Bool
  authorityKnown : Bool
  confidenceOk : Bool
  isFresh : Bool

def routeStNF (p : StateClaimPacket) : RouteStNF :=
  if !p.versionPresent || !p.causalContextPresent then .CausalGap
  else if !p.authorityKnown then .AuthorityUnknown
  else if !p.confidenceOk then .ConfidenceBelowThreshold
  else if !p.isFresh then .Stale
  else .Accept

structure CDCEvidencePacket where
  changedAttrs : List String
  hasBeforeAfterPredicate : Bool
  hasBeforeAfterGroupKey : Bool

def routeCDCEF (p : CDCEvidencePacket) : CanonicalTerminal :=
  if p.changedAttrs.isEmpty || !p.hasBeforeAfterPredicate || !p.hasBeforeAfterGroupKey then
    .BudgetUnknown
  else .Preserve

structure LossLedgerEntry where
  fieldName : String
  reason : String
  authorityEffect : AuthorityEffect := .None

structure EvidenceCertificate where
  certId : String
  erasedDistinctions : List String
  lossLedger : List LossLedgerEntry
  verifierOutcome : Option Bool

def is_certf_compliant (c : EvidenceCertificate) : Bool :=
  !(c.certId.isEmpty) &&
  (match c.erasedDistinctions with | [] => true | _ :: _ => !(c.lossLedger.isEmpty))

structure Event13Tuple (B C X O D H Ω ΔC I P : Type) where
  f1_B : B; f2_Cminus : C; f3_xminus : X; f4_o : O; f5_D : D
  f6_Cplus : C; f7_xplus : X; f8_Hxminus : H; f9_Omegaminus : Ω
  f10_Omegaplus : Ω; f11_DeltaC : ΔC; f12_I : I; f13_p : P

structure Kernel4Tuple (B C X Ω : Type) where
  B_field : B; C_field : C; x_field : X; Omega_field : Ω

def ddanfProjectKernel {B C X O D H Ω ΔC I P : Type}
    (e : Event13Tuple B C X O D H Ω ΔC I P) : Kernel4Tuple B C X Ω :=
  ⟨e.f1_B, e.f6_Cplus, e.f7_xplus, e.f10_Omegaplus⟩

structure ProvSemiring (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  add_comm : ∀ a b, add a b = add b a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

inductive QuantifierBlock where | Exists | Forall deriving DecidableEq, Repr

def alternationDepth : List QuantifierBlock → Nat
  | [] => 0
  | [_] => 1
  | q1 :: q2 :: rest =>
    if q1 = q2 then alternationDepth (q2 :: rest)
    else 1 + alternationDepth (q2 :: rest)

def routeQANF (isPrenex : Bool) (prefixBlocks : List QuantifierBlock)
    (maxAlt stepsUsed stepBudget : Nat) : CanonicalTerminal :=
  if !isPrenex || decide (alternationDepth prefixBlocks > maxAlt) then .Reject
  else if stepsUsed > stepBudget then .BudgetUnknown
  else .Preserve

inductive RouteFCNF where
  | FlowOk | BackpressureRequired | DropLedgerRequired | ReorderViolation
  | DuplicateSuppressed | CapacityExceeded | ReplayWindowExpired
  deriving DecidableEq, Repr

def RouteFCNF.toCanonical : RouteFCNF → CanonicalTerminal
  | .FlowOk => .Escalate
  | .BackpressureRequired => .Serialize
  | .DropLedgerRequired => .Escalate
  | .ReorderViolation => .Reject
  | .DuplicateSuppressed => .Repair
  | .CapacityExceeded => .Refuse
  | .ReplayWindowExpired => .Refuse

def isMonotoneNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isMonotoneNat (b :: rest)

def routeFCNF (offsets : List Nat) (droppedCount : Nat) (lossLedgerPresent : Bool)
    (queueLen capacity : Nat) : RouteFCNF :=
  if !isMonotoneNat offsets then .ReorderViolation
  else if queueLen > capacity then .CapacityExceeded
  else if decide (droppedCount > 0) && !lossLedgerPresent then .DropLedgerRequired
  else .FlowOk

def routeHENF (claimsInterior : Bool) (liftWitnessPresent : Bool)
    (conservationOk : Bool) (irreversibleLoss : Bool) (lossLedgerPresent : Bool) : CanonicalTerminal :=
  if !conservationOk then .Reject
  else if claimsInterior && !liftWitnessPresent then .Refuse
  else if irreversibleLoss && !lossLedgerPresent then .Refuse
  else .Escalate

def routeLRBNF (topologyKnown : Bool) (dist radius velocity dt : Nat)
    (outsideResidualLedger : Bool) : CanonicalTerminal :=
  if !topologyKnown then .BudgetUnknown
  else if dist ≤ velocity * dt + radius then .Preserve
  else if outsideResidualLedger then .Escalate
  else .Refuse

def route7NF (observerEntangled : Bool) (authoritySeparated : Bool) : CanonicalTerminal :=
  if observerEntangled then .Escalate
  else if !authoritySeparated then .Decompose
  else .Escalate

def routeBellCNF (claimsGlobal : Bool) (gluingWitnessPresent : Bool) : CanonicalTerminal :=
  if claimsGlobal && !gluingWitnessPresent then .Refuse
  else if gluingWitnessPresent then .Preserve
  else .Escalate

def routeXGauge (skeletonDeclared : Bool) (erasedDistinctions : Bool)
    (lossLedgerPresent : Bool) : CanonicalTerminal :=
  if !skeletonDeclared then .Refuse
  else if erasedDistinctions && !lossLedgerPresent then .Refuse
  else .Quarantine

inductive QCNFTestKind where
  | report_sufficiency (matrixDim numMatrices : Nat)
  | positive_joint_extension (chshCoords : List ExactRat)
  | sector_purification (weights : List ExactRat) (ancillaSizes : List Nat)
  deriving Repr

def is_qcnf_budget_admitted : QCNFTestKind → Bool
  | .report_sufficiency dim n => decide (dim ≤ 8) && decide (n ≤ 64)
  | .positive_joint_extension coords => decide (coords.length = 16)
  | .sector_purification ws ancs =>
    decide (ancs.length ≤ 64) &&
    allB (fun k => decide (0 < k) && decide (k ≤ 64)) ancs &&
    ExactRat.equivB (ws.foldl ExactRat.add ExactRat.zero) ExactRat.one

def routeQONF (claimsOnticPromotion : Bool) (gluingWitnessPresent : Bool)
    (measureRulePresent : Bool) : CanonicalTerminal :=
  if claimsOnticPromotion && !gluingWitnessPresent then .Refuse
  else if !measureRulePresent then .BudgetUnknown
  else .Quarantine


/-! ============================================================================
    SECTION 15: SYMBOL GAME LLM TURN PAYLOAD V1 (`omega.symbol-game.llm-turn.v1`)
    ============================================================================ -/

inductive LlmRole where
  | user | assistant | system | tool
  deriving DecidableEq, Repr

inductive LlmTurnKind where
  | prose | code_change | claimed_result | tool_result | status
  deriving DecidableEq, Repr

def LlmTurnKind.isConsequential : LlmTurnKind → Bool
  | .code_change => true
  | .claimed_result => true
  | _ => false

inductive RequiredReplyField where
  | PACKET_ID | PARENT | CANDIDATE | RUN_ROOT | OPEN_OBSTRUCTIONS | AUTHORITY_EFFECT
  deriving DecidableEq, Repr

def lowerHexChars : List Char :=
  ['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

def isSha256Hex64 (cs : List Char) : Bool :=
  decide (cs.length = 64) && allB (fun c => memB c lowerHexChars) cs

def isOptSha256Hex64 : Option (List Char) → Bool
  | none => true
  | some cs => isSha256Hex64 cs

structure LlmTurnPayloadV1 where
  objectiveLen : Nat
  role : LlmRole
  turnKind : LlmTurnKind
  contentSha256 : List Char
  contentByteCount : Nat
  candidateBudget : Nat
  operationBudget : Nat
  requiredReplyFields : List RequiredReplyField
  parentPacketId : Option (List Char)
  conversationRootId : Option (List Char)
  authorityEffect : AuthorityEffect := .None
  hasForbiddenModelVerdictField : Bool := false -- forbids `passed`/`verified`/`promotion_eligible`
  deriving DecidableEq, Repr

inductive RouteLlmTurn where
  | AcceptTypedTurn
  | ProsePromptRefused
  | RejectForbiddenModelField
  | RejectSchemaViolation
  deriving DecidableEq, Repr

def RouteLlmTurn.toCanonical : RouteLlmTurn → CanonicalTerminal
  | .AcceptTypedTurn => .Preserve
  | .ProsePromptRefused => .Refuse
  | .RejectForbiddenModelField => .Reject
  | .RejectSchemaViolation => .Reject

def is_llm_turn_v1_valid (p : LlmTurnPayloadV1) : Bool :=
  decide (1 ≤ p.objectiveLen) && decide (p.objectiveLen ≤ 8192) &&
  isSha256Hex64 p.contentSha256 &&
  decide (p.contentByteCount ≤ 1048576) &&
  decide (1 ≤ p.candidateBudget) && decide (p.candidateBudget ≤ 32) &&
  decide (1 ≤ p.operationBudget) && decide (p.operationBudget ≤ 4096) &&
  decide (1 ≤ p.requiredReplyFields.length) && decide (p.requiredReplyFields.length ≤ 32) &&
  pairwiseDistinctB p.requiredReplyFields &&
  isOptSha256Hex64 p.parentPacketId &&
  isOptSha256Hex64 p.conversationRootId &&
  !(p.hasForbiddenModelVerdictField)

def routeLlmTurn (packetPresent : Bool) (p : LlmTurnPayloadV1) : RouteLlmTurn :=
  if p.hasForbiddenModelVerdictField then .RejectForbiddenModelField
  else if !packetPresent then
    if p.turnKind.isConsequential then .ProsePromptRefused else .AcceptTypedTurn
  else if is_llm_turn_v1_valid p then .AcceptTypedTurn
  else if p.turnKind.isConsequential then .ProsePromptRefused
  else .RejectSchemaViolation

/-- Model-authored `passed`/`verified`/`promotion_eligible` fields always fail closed. -/
theorem llm_turn_forbids_model_authored_verdict (packetPresent : Bool) (p : LlmTurnPayloadV1)
    (hforb : p.hasForbiddenModelVerdictField = true) :
    routeLlmTurn packetPresent p = .RejectForbiddenModelField := by
  unfold routeLlmTurn
  rw [hforb]
  rfl

/-- Consequential turns (`code_change`, `claimed_result`) without a valid packet refuse loudly. -/
theorem llm_turn_consequential_requires_valid_packet (p : LlmTurnPayloadV1)
    (hnf : p.hasForbiddenModelVerdictField = false)
    (hcons : p.turnKind.isConsequential = true) :
    routeLlmTurn false p = .ProsePromptRefused := by
  unfold routeLlmTurn
  rw [hnf, hcons]
  rfl

theorem llm_turn_authority_always_none (p : LlmTurnPayloadV1) :
    p.authorityEffect = AuthorityEffect.None := by
  cases p.authorityEffect
  rfl


/-! ============================================================================
    SECTION 16: 6-SLOT BQNF PROMPT COMPILER & FAIL-CLOSED CYBERNETIC IMMUNE GATE
    ============================================================================ -/

inductive PromptSlotKind where
  | IntentAnalysis
  | EntityExtraction
  | ContextRecognition
  | LogicStructure
  | DataReference
  | OutputFormat
  deriving DecidableEq, Repr

def allPromptSlots : List PromptSlotKind :=
  [.IntentAnalysis, .EntityExtraction, .ContextRecognition,
   .LogicStructure, .DataReference, .OutputFormat]

inductive BindingStatus where | Confirmed | Derived | Unbound
  deriving DecidableEq, Repr

inductive ImmuneTokenClass where
  | ValidatedMathToken
  | HallucinatedToken
  | InventedFact
  | FalseData
  | CorruptedSequence
  deriving DecidableEq, Repr

inductive FailClosedGateVerdict where
  | VerifiedOutput
  | RejectedOutput
  deriving DecidableEq, Repr

def FailClosedGateVerdict.toCanonical : FailClosedGateVerdict → CanonicalTerminal
  | .VerifiedOutput => .Preserve
  | .RejectedOutput => .Reject

structure PromptImmuneGatePacket where
  parsedSlots : List PromptSlotKind
  scratchpadBindings : List BindingStatus
  tokens : List ImmuneTokenClass
  verificationCheckPassed : Bool
  factualityCheckPassed : Bool
  authorityEffect : AuthorityEffect := .None

def isTokenAdmitted : ImmuneTokenClass → Bool
  | .ValidatedMathToken => true
  | _ => false

def isBindingGround : BindingStatus → Bool
  | .Confirmed => true
  | .Derived => true
  | .Unbound => false

def evaluateImmuneGate (p : PromptImmuneGatePacket) : FailClosedGateVerdict :=
  if subsetB allPromptSlots p.parsedSlots &&
     allB isBindingGround p.scratchpadBindings &&
     allB isTokenAdmitted p.tokens &&
     p.verificationCheckPassed &&
     p.factualityCheckPassed then
    .VerifiedOutput
  else
    .RejectedOutput

/-- **Fail-Closed Cybernetic Immune Gate Soundness**:
    Any hallucinated, invented, false, or corrupted token forces `RejectedOutput`. -/
theorem immune_gate_blocks_any_hallucination (p : PromptImmuneGatePacket)
    (tok : ImmuneTokenClass) (hmem : memP tok p.tokens) (hbad : isTokenAdmitted tok = false) :
    evaluateImmuneGate p = .RejectedOutput := by
  unfold evaluateImmuneGate
  have hnotall : allB isTokenAdmitted p.tokens = false := by
    cases hall : allB isTokenAdmitted p.tokens with
    | false => rfl
    | true =>
      have ht := (allB_eq_true_iff isTokenAdmitted p.tokens).mp hall tok hmem
      rw [hbad] at ht
      exact Bool.noConfusion ht
  rw [hnotall]
  cases subsetB allPromptSlots p.parsedSlots <;>
    cases allB isBindingGround p.scratchpadBindings <;>
    cases p.verificationCheckPassed <;>
    cases p.factualityCheckPassed <;> rfl


/-! ============================================================================
    SECTION 17: SQL CANDIDATE COVERAGE, CLASSICAL 0NF..6NF & BQNF CDC WITNESSES
    ============================================================================ -/

/-- Exact Lean mirror of `nf_candidate_problems`, `nf_candidate_carrier`,
    `nf_candidate_checks`, and the `nf_candidate_coverage` SQL view. -/
inductive CandidateVerdict where | accept | reject | refuse
  deriving DecidableEq, Repr

structure CandidateProblem (Id Digest : Type) where
  problemId : Id
  carrierDigest : Option Digest
  declaredCount : Nat
  authorityEffect : AuthorityEffect := .None

structure CandidateCarrierRow (Id Digest : Type) where
  problemId : Id
  candidateId : Id
  inputDigest : Digest
  deriving DecidableEq, Repr

structure CandidateCheckRow (Id Digest : Type) where
  problemId : Id
  candidateId : Id
  inputDigest : Digest
  verdict : CandidateVerdict
  evidenceDigest : Digest
  deriving DecidableEq, Repr

def isExhaustiveCoverage {Id Digest : Type} [DecidableEq Id] [DecidableEq Digest]
    (p : CandidateProblem Id Digest)
    (carrier : List (CandidateCarrierRow Id Digest))
    (checks : List (CandidateCheckRow Id Digest)) : Bool :=
  let cRows := carrier.filter (fun r => decide (r.problemId = p.problemId))
  let kRows := checks.filter (fun r => decide (r.problemId = p.problemId))
  let cIds := cRows.map (fun r => r.candidateId)
  let kIds := kRows.map (fun r => r.candidateId)
  let digestOk :=
    allB (fun k =>
      allB (fun c =>
        if k.candidateId = c.candidateId then decide (k.inputDigest = c.inputDigest)
        else true) cRows) kRows
  match p.carrierDigest with
  | none => false
  | some _ =>
    decide (0 < p.declaredCount) &&
    decide (cRows.length = p.declaredCount) &&
    decide (kRows.length = p.declaredCount) &&
    pairwiseDistinctB cIds &&
    pairwiseDistinctB kIds &&
    subsetB cIds kIds &&
    subsetB kIds cIds &&
    digestOk

/-- Witness: Structural exhaustiveness holds even when every candidate verdict is `reject` or `refuse`,
    proving coverage receipts concern structural exhaustiveness, not verifier truth or authority. -/
def exProblem : CandidateProblem Nat Nat := ⟨1, some 999, 2, .None⟩
def exCarrier : List (CandidateCarrierRow Nat Nat) := [⟨1, 10, 100⟩, ⟨1, 20, 200⟩]
def exChecksAllRefused : List (CandidateCheckRow Nat Nat) :=
  [⟨1, 10, 100, .reject, 501⟩, ⟨1, 20, 200, .refuse, 502⟩]

theorem coverage_exhaustive_even_when_all_rejected :
    isExhaustiveCoverage exProblem exCarrier exChecksAllRefused = true := rfl

/-- Exact Lean verification of the Classical SQL 0NF -> 2NF -> BCNF progression. -/
inductive StudentAttr where
  | student_id | student_name | course_code | course_title | instructor_id | instructor_office
  deriving DecidableEq, Repr

def student1NFKeys : List (List StudentAttr) := [[.student_id, .course_code]]
def student1NFFDs : List (FD StudentAttr) :=
  [ ⟨[.student_id], [.student_name]⟩
  , ⟨[.course_code], [.course_title]⟩
  , ⟨[.student_id, .course_code], [.instructor_id, .instructor_office]⟩
  , ⟨[.instructor_id], [.instructor_office]⟩ ]

def student2NFRegKeys : List (List StudentAttr) := [[.student_id, .course_code]]
def student2NFRegFDs : List (FD StudentAttr) :=
  [ ⟨[.student_id, .course_code], [.instructor_id, .instructor_office]⟩
  , ⟨[.instructor_id], [.instructor_office]⟩ ]

theorem sql_student_1nf_fails_3nf : is_3nf_compliant_fds student1NFKeys student1NFFDs = false := rfl
theorem sql_student_2nf_reg_fails_3nf : is_3nf_compliant_fds student2NFRegKeys student2NFRegFDs = false := rfl
theorem sql_student_bcnf_students_ok :
    is_bcnf_compliant [[StudentAttr.student_id]] [⟨[.student_id], [.student_name]⟩] = true := rfl
theorem sql_student_bcnf_courses_ok :
    is_bcnf_compliant [[StudentAttr.course_code]] [⟨[.course_code], [.course_title]⟩] = true := rfl
theorem sql_student_bcnf_instructors_ok :
    is_bcnf_compliant [[StudentAttr.instructor_id]] [⟨[.instructor_id], [.instructor_office]⟩] = true := rfl
theorem sql_student_bcnf_regs_ok :
    is_bcnf_compliant [[StudentAttr.student_id, .course_code]]
      [⟨[.student_id, .course_code], [.instructor_id]⟩] = true := rfl

/-- 6NF cross-table key completeness (`unmatched_student_6nf_keys`). -/
def unmatched6NFKeys {K : Type} [DecidableEq K] (keysA keysB : List K) : List K :=
  diffL keysA keysB ++ diffL keysB keysA

theorem unmatched6NFKeys_empty_iff {K : Type} [DecidableEq K] (keysA keysB : List K) :
    (∀ k, ¬ memP k (unmatched6NFKeys keysA keysB)) ↔ (∀ k, memP k keysA ↔ memP k keysB) := by
  unfold unmatched6NFKeys
  constructor
  · intro h k
    constructor
    · intro ha
      cases hb : memB k keysB with
      | true => exact (memB_eq_true_iff k keysB).mp hb
      | false =>
        have hnb : ¬ memP k keysB := fun hp =>
          Bool.noConfusion (hb.symm.trans ((memB_eq_true_iff k keysB).mpr hp))
        exact False.elim (h k ((memP_append k _ _).mpr (Or.inl ((memP_diffL k _ _).mpr ⟨ha, hnb⟩))))
    · intro hb
      cases ha : memB k keysA with
      | true => exact (memB_eq_true_iff k keysA).mp ha
      | false =>
        have hna : ¬ memP k keysA := fun hp =>
          Bool.noConfusion (ha.symm.trans ((memB_eq_true_iff k keysA).mpr hp))
        exact False.elim (h k ((memP_append k _ _).mpr (Or.inr ((memP_diffL k _ _).mpr ⟨hb, hna⟩))))
  · intro heq k hm
    cases (memP_append k _ _).mp hm with
    | inl h1 =>
      match (memP_diffL k _ _).mp h1 with
      | ⟨ha, hnb⟩ => exact hnb ((heq k).mp ha)
    | inr h2 =>
      match (memP_diffL k _ _).mp h2 with
      | ⟨hb, hna⟩ => exact hna ((heq k).mpr hb)

/-- Exact additive SPJA cache maintenance (`base_sales`, `region_sales_cache`, `sales_cdc_log`)
    in exact integer/rational arithmetic (ZFNF discipline — zero floating-point drift). -/
inductive SalesCDCEvent (Region : Type) where
  | insert (saleId : Nat) (newRegion : Region) (newAmount : Int)
  | delete (saleId : Nat) (oldRegion : Region) (oldAmount : Int)
  | update (saleId : Nat) (oldRegion : Region) (oldAmount : Int)
           (newRegion : Region) (newAmount : Int)
  deriving DecidableEq, Repr

structure RegionAgg where
  totalSales : Int
  saleCount : Int
  deriving DecidableEq, Repr

def recomputeRegion {Region : Type} [DecidableEq Region]
    (reg : Region) : List (Nat × Region × Int) → RegionAgg
  | [] => ⟨0, 0⟩
  | (_, r, amt) :: rest =>
    let sub := recomputeRegion reg rest
    if r = reg then ⟨sub.totalSales + amt, sub.saleCount + 1⟩ else sub

def applyAdditiveInsertDelta {Region : Type} [DecidableEq Region]
    (reg newRegion : Region) (newAmount : Int) (agg : RegionAgg) : RegionAgg :=
  if newRegion = reg then ⟨agg.totalSales + newAmount, agg.saleCount + 1⟩ else agg

/-- **BQNF Additive Insert Soundness (`bqnf.boundary_repair_soundness`)**:
    Applying the witnessed exact insert delta to the cached aggregate equals full recomputation. -/
theorem bqnf_additive_insert_agrees_with_recompute {Region : Type} [DecidableEq Region]
    (reg newRegion : Region) (saleId : Nat) (newAmount : Int)
    (rows : List (Nat × Region × Int)) :
    applyAdditiveInsertDelta reg newRegion newAmount (recomputeRegion reg rows) =
      recomputeRegion reg ((saleId, newRegion, newAmount) :: rows) := by
  unfold applyAdditiveInsertDelta recomputeRegion
  cases decEq newRegion reg with
  | isTrue heq => simp [heq]
  | isFalse hne => simp [hne]


/-! ============================================================================
    SECTION 18: UNIFIED NORMAL FORM CONTRACT REGISTRY (ALL 92 CONTRACTS)
    ============================================================================ -/

private def mkTrueNF (dom form : List Char) (id short name : String) : ContractMeta :=
  { stem := ⟨['n', 'f'], dom, form⟩
  , id := id, shortName := short, name := name, family := .shape
  , kind := .normal_form_contract, level := .normal_form
  , dataPosture := .at_rest, mathPosture := .operational
  , theoryStatus := .established, contractStatus := .active
  , verificationStatus := .machine_checked
  , quadrilateral := ⟨true, true, true⟩ }

private def mkExtNF (dom form : List Char) (id short name : String) (fam : ContractFamily)
    (posture : DataPosture) (status : ContractStatus := .draft) : ContractMeta :=
  { stem := ⟨['n', 'f'], dom, form⟩
  , id := id, shortName := short, name := name, family := fam
  , kind := .normal_form_contract, level := .normal_form
  , dataPosture := posture, mathPosture := .operational
  , theoryStatus := .proposed, contractStatus := status
  , verificationStatus := .machine_checked
  , quadrilateral := ⟨false, true, true⟩ }

private def dClassical : List Char := ['c','l','a','s','s','i','c','a','l']
private def dBridge    : List Char := ['b','r','i','d','g','e']
private def dOper      : List Char := ['o','p','e','r','a','t','i','o','n','a','l']
private def dChange    : List Char := ['c','h','a','n','g','e']
private def dCoda      : List Char := ['c','o','d','a']
private def dMssn      : List Char := ['m','s','s','n']
private def dCochain   : List Char := ['c','o','c','h','a','i','n']
private def dAi        : List Char := ['a','i']
private def dFsp       : List Char := ['f','s','p']
private def dPhysics   : List Char := ['p','h','y','s','i','c','s']
private def dPfp       : List Char := ['p','f','p']
private def dComp      : List Char := ['c','o','m','p','i','l','a','t','i','o','n']
private def dRepr      : List Char := ['r','e','p','r','e','s','e','n','t','a','t','i','o','n']
private def dRuntime   : List Char := ['r','u','n','t','i','m','e']
private def dRec       : List Char := ['r','e','c','u','r','s','i','o','n']
private def dCohom     : List Char := ['c','o','h','o','m','o','l','o','g','y']
private def dDdc       : List Char := ['d','d','c']
private def dDeriv     : List Char := ['d','e','r','i','v','a','t','i','o','n']
private def dOnto      : List Char := ['o','n','t','o','l','o','g','y']
private def dEpist     : List Char := ['e','p','i','s','t','e','m','i','c']
private def dSec       : List Char := ['s','e','c','u','r','i','t','y']
private def dEvid      : List Char := ['e','v','i','d','e','n','c','e']
private def dLogic     : List Char := ['l','o','g','i','c']
private def dMotion    : List Char := ['m','o','t','i','o','n']
private def dExp       : List Char := ['e','x','p','e','r','i','m','e','n','t','a','l']
private def dProto     : List Char := ['p','r','o','t','o','c','o','l']

def allContracts : List ContractMeta :=
  [ -- Classical Relational Spectrum (14)
    mkExtNF  dClassical ['0','n','f'] "nf.classical.0nf" "0NF" "Raw / Unnormalized Form" .shape .at_rest
  , mkTrueNF dClassical ['1','n','f'] "nf.classical.1nf" "1NF" "Atomic Domain First Normal Form"
  , mkTrueNF dClassical ['2','n','f'] "nf.classical.2nf" "2NF" "Full Functional Dependency Second Normal Form"
  , mkTrueNF dClassical ['3','n','f'] "nf.classical.3nf" "3NF" "Third Normal Form"
  , mkTrueNF dClassical ['e','k','n','f'] "nf.classical.eknf" "EKNF" "Elementary Key Normal Form"
  , mkTrueNF dClassical ['b','c','n','f'] "nf.classical.bcnf" "BCNF" "Boyce-Codd Normal Form"
  , mkTrueNF dClassical ['4','n','f'] "nf.classical.4nf" "4NF" "Multivalued Dependency Fourth Normal Form"
  , mkTrueNF dClassical ['e','t','n','f'] "nf.classical.etnf" "ETNF" "Essential Tuple Normal Form"
  , mkTrueNF dClassical ['r','f','n','f'] "nf.classical.rfnf" "RFNF" "Redundancy-Free / Key-Component Normal Form"
  , mkTrueNF dClassical ['s','k','n','f'] "nf.classical.sknf" "SKNF" "Superkey Normal Form (5NFR)"
  , mkTrueNF dClassical ['5','n','f'] "nf.classical.5nf" "5NF" "Project-Join / Fifth Normal Form"
  , mkTrueNF dClassical ['6','n','f'] "nf.classical.6nf" "6NF" "Sixth Normal Form"
  , mkExtNF  dClassical ['d','k','n','f'] "nf.classical.dknf" "DKNF" "Domain-Key Normal Form" .shape .at_rest .active
  , mkExtNF  dClassical ['n','f','2'] "nf.classical.nf2" "NF2" "Non-First Normal Form Nested Relation Form" .shape .at_rest
    -- Bridge & Operational SQL (2)
  , mkExtNF  dBridge ['w','i','r'] "nf.bridge.wir_relvar" "WIR-Relvar Bridge" "WIR to Relvar Bridge Contract" .bridge .in_transformation
  , mkExtNF  dOper ['s','q','l'] "nf.operational.schema-totality" "SQL-TOTAL" "Declared SQL Key Projection and Candidate Totality Profile" .evidence .at_rest .active
    -- Change, Cochain, Hodge, Topology & Agent-State Cohomology (9)
  , mkExtNF  dChange ['b','q','n','f'] "nf.change.bqnf" "BQNF" "Boundary-Quotient Normal Form" .change .in_motion
  , mkExtNF  dChange ['b','q','n','f','_','f','s','p'] "nf.change.bqnf_fsp" "BQNF-FSP" "Boundary-Quotient Repair (FSP)" .change .in_motion
  , mkExtNF  dCoda ['g','b','q','n','f'] "nf.coda.gbqnf" "GBQNF" "Generalized Boundary-Quotient Normal Form" .change .in_motion
  , mkExtNF  dMssn ['b','q','n','f'] "nf.mssn.bqnf" "MSSN-BQNF" "MSS-N Boundary-Quotient Normal Form" .change .in_motion
  , mkExtNF  dChange ['r','q'] "nf.change.rational_quotient" "RATIONAL_QUOTIENT" "Rational Cochain Quotient Section" .change .in_transformation .active
  , mkExtNF  dChange ['s','s'] "nf.change.sign_switching" "SIGN_SWITCHING" "Binary Graph Sign Switching Section" .change .in_transformation .active
  , mkExtNF  dCochain ['d','h','n','f'] "nf.cochain.dhnf" "DHNF" "Discrete Hodge Normal Form" .shape .at_rest
  , mkExtNF  dCoda ['t','s','n','f'] "nf.coda.tsnf" "TSNF" "Topological Simplex Normal Form" .topology .at_rest
  , mkExtNF  dAi ['a','s','c','n','f'] "nf.ai.ascnf" "ASCNF" "Agent-State Cohomology Normal Form" .experimental .in_motion
    -- FSP & Physics (7)
  , mkExtNF  dFsp ['b','s','s','n','f'] "nf.fsp.bssnf" "BSS-NF" "Binary Sign-Switching Normal Form" .representation .at_rest
  , mkExtNF  dFsp ['m','i','c','n','f'] "nf.fsp.micnf" "MIC-NF" "Meron Involutive Cancellation Normal Form" .representation .in_transformation
  , mkExtNF  dChange ['f','s','i','g','n'] "nf.change.bqnf_fermion_sign" "BQNF-FSIGN" "BQNF Instance for Fermion Sign Problem" .change .in_transformation .active
  , mkExtNF  dPhysics ['f','s','i','g','n'] "nf.physics.bqnf_fsign" "BQNF-FSIGN" "Fermion Sign Problem BQNF (v1.3)" .representation .in_motion
  , mkExtNF  dPhysics ['r','b','n','f'] "nf.physics.bianchi_regge" "RBNF" "Regge-Bianchi Normal Form" .physics .at_rest
  , mkExtNF  dPhysics ['r','e','g','g','e'] "nf.physics.bqnf_regge" "BQNF-REGGE" "BQNF for Regge Geometrodynamics" .physics .in_motion
  , mkExtNF  dPhysics ['c','d','t'] "nf.physics.cdt_fermion_sign" "CDT-FSIGN-NF" "4D CDT Fermionic Grassmann & BQNF Sign NF" .physics .in_motion
    -- CODA, PFP, Compilation, Representation & Runtime (10)
  , mkExtNF  dPfp ['p','f','n','f'] "nf.pfp.pfnf" "PFNF" "Proposal Fidelity Normal Form" .coda .in_transformation
  , mkExtNF  dCoda ['e','q','n','f'] "nf.coda.eqnf" "EQNF" "Epistemic Quotient Normal Form" .epistemic .at_rest
  , mkExtNF  dCoda ['m','u','r'] "nf.coda.mur_transport" "coda_mur" "CODA-MUR Representation Transport Contract" .coda .in_motion
  , mkExtNF  dComp ['c','p','n','f'] "nf.compilation.cpnf" "CpNF" "Compilation Normal Form" .compilation .in_transformation
  , mkExtNF  dRepr ['t','b','n','f'] "nf.representation.tbnf" "TBNF" "Token-Bounded Normal Form" .representation .at_rest
  , mkExtNF  dRepr ['d','b','c','n','f'] "nf.representation.dbcnf" "DBCNF" "De Bruijn / Cyclic Rotation Normal Form" .representation .at_rest
  , mkExtNF  dMssn ['m','s','s','n','f'] "nf.mssn.mssnf" "MSSNF" "Minimal Symbol System Normal Form" .shape .in_motion
  , mkExtNF  dRuntime ['z','f','n','f'] "nf.runtime.zfnf" "ZFNF" "Zero-Float / Exact Rational Normal Form" .runtime .at_rest
  , mkExtNF  dRec ['a','s','r','f'] "nf.recursion.asrf" "ASRF" "Autopoietic Self-Reference Refusal Form" .recursion .in_motion
  , mkExtNF  dCohom ['a','c','n','f'] "nf.cohomology.acnf" "ACNF" "Autopoietic Cohomology Normal Form (Deprecated Alias of ASRF)" .experimental .in_motion .deprecated
    -- DDC Operational Normal Forms (8)
  , mkExtNF  dDdc ['h','c','n','f'] "nf.ddc.hodge_canonical" "HCNF" "Hodge Canonical Normal Form" .shape .at_rest .active
  , mkExtNF  dDdc ['t','m','n','f'] "nf.ddc.trace_merkle" "TMNF" "Trace Merkle Normal Form" .runtime .in_motion .active
  , mkExtNF  dDdc ['c','b','n','f'] "nf.ddc.context_boundary" "CBNF" "Context Boundary Normal Form" .topology .at_rest .active
  , mkExtNF  dDdc ['l','l','n','f'] "nf.ddc.loss_ledger" "LLNF" "Loss Ledger Normal Form" .transport .at_rest .active
  , mkExtNF  dDdc ['r','r','n','f'] "nf.ddc.refusal_receipt" "RRNF" "Refusal Receipt Normal Form" .evidence .at_rest .active
  , mkExtNF  dDdc ['t','p','n','f'] "nf.ddc.terminal_partition" "TPNF" "Terminal Partition Normal Form" .authority .at_rest .active
  , mkExtNF  dDdc ['l','n','l','f'] "nf.ddc.lift_ledger" "LNLF" "Lift Ledger Normal Form" .transport .in_motion .active
  , mkExtNF  dDdc ['d','w','n','f'] "nf.ddc.dual_witness" "DWNF" "Dual Witness Normal Form" .evidence .at_rest .active
    -- Derivation & Ontology (11)
  , mkExtNF  dDeriv ['p','d','n','f'] "nf.derivation.pdnf" "PDNF" "Primitive Difference Normal Form" .derivation .at_rest
  , mkExtNF  dDeriv ['a','p','n','f'] "nf.derivation.apnf" "APNF" "Constructive Apartness Normal Form" .derivation .at_rest
  , mkExtNF  dDeriv ['o','b','n','f'] "nf.derivation.obnf" "OBNF" "Obstruction Relativization Normal Form" .derivation .in_motion
  , mkExtNF  dDeriv ['a','o','n','f'] "nf.derivation.aonf" "AONF" "Active Obstruction Normal Form" .derivation .in_motion
  , mkExtNF  dDeriv ['r','p','n','f'] "nf.derivation.rpnf" "RPNF" "Replay Provenance Normal Form" .derivation .in_motion
  , mkExtNF  dDeriv ['s','c','n','f'] "nf.derivation.scnf" "SCNF" "Separation Cost Normal Form" .derivation .in_motion
  , mkExtNF  dDeriv ['i','g','n','f'] "nf.derivation.ignf" "IGNF" "Isomorphism Gauge Normal Form" .derivation .at_rest
  , mkExtNF  dDeriv ['i','r','n','f'] "nf.derivation.irnf" "IRNF" "Integer Ray Normal Form" .derivation .at_rest
  , mkExtNF  dDeriv ['l','s','n','f'] "nf.derivation.lsnf" "LSNF" "Lawful Skeletal Filtration Normal Form" .derivation .in_motion
  , mkExtNF  dDeriv ['s','e','r','n','f'] "nf.derivation.sernf" "SERNF" "Split Extension-Retraction Normal Form" .derivation .in_transformation
  , mkExtNF  dOnto ['a','i','n','f'] "nf.ontology.ainf" "AINF" "Adjoint-Invariant Normal Form" .derivation .in_motion
    -- Epistemic, Security, Evidence, Motion, Logic, Experimental & Protocol (31)
  , mkExtNF  dEpist ['a','n','f'] "nf.epistemic.authority" "ANF" "Authority Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['c','n','f'] "nf.epistemic.cnf" "CNF" "Context Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['e','f','n','f'] "nf.epistemic.efnf" "EFNF" "Endogenous Fidelity Normal Form" .epistemic .at_rest
  , mkExtNF  dSec ['e','f','n','f'] "nf.security.efnf" "EFNF" "Epistemic-Fibration Normal Form" .security .at_rest
  , mkExtNF  dEpist ['e','n','f'] "nf.epistemic.enf" "ENF" "Epistemic Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['f','n','f'] "nf.epistemic.freshness" "FNF" "Freshness Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['l','n','f'] "nf.epistemic.location" "LNF" "Location Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['n','a','r'] "nf.epistemic.nar_nf" "NAR-NF" "Non-Authoritative Realization Normal Form" .epistemic .at_rest
  , mkExtNF  dEpist ['o','b','s'] "nf.epistemic.observer" "ObsNF" "Observer Normal Form" .epistemic .at_rest
  , mkExtNF  dEpist ['o','d','n','f'] "nf.epistemic.odnf" "ODNF" "Observer Distinguishability Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['o','n','f'] "nf.epistemic.onf" "ONF" "Orchestration Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['p','v','n','f'] "nf.epistemic.pvnf" "PvNF" "Provenance Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['r','n','f'] "nf.epistemic.replica" "RNF" "Replica Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['s','n','n','f'] "nf.epistemic.snnf" "SnNF" "Stripe Normal Form" .epistemic .in_motion
  , mkExtNF  dEpist ['s','t','n','f'] "nf.epistemic.state" "StNF" "State Normal Form" .epistemic .in_motion
  , mkExtNF  dEvid ['c','d','c'] "nf.evidence.cdc" "CDCEF" "CDC Evidence Form" .evidence .at_rest
  , mkExtNF  dEvid ['c','e','r','t'] "nf.evidence.certificate" "CertF" "Certificate Form" .evidence .at_rest
  , mkExtNF  dEvid ['d','d','a','n','f'] "nf.evidence.ddanf" "DDANF" "Deterministic Data-Flow Architecture Normal Form" .evidence .in_motion
  , mkExtNF  dEvid ['l','l','f'] "nf.evidence.loss_ledger" "LLF" "Loss Ledger Form" .evidence .at_rest
  , mkExtNF  dEvid ['p','r','o','v'] "nf.evidence.provenance" "ProvF" "Provenance Form" .evidence .at_rest
  , mkExtNF  dLogic ['q','a','n','f'] "nf.logic.qanf" "QANF" "Quantifier Alternation Normal Form" .experimental .at_rest
  , mkExtNF  dMotion ['f','c','n','f'] "nf.motion.flow_control" "FCNF" "Flow Control Normal Form" .motion .in_motion
  , mkExtNF  dMotion ['h','e','n','f'] "nf.motion.horizon_emission" "HENF" "Horizon Emission Normal Form" .motion .in_motion
  , mkExtNF  dMotion ['l','r','b'] "nf.motion.locality_lrb" "LRBNF" "Lieb-Robinson Locality Normal Form" .motion .in_motion
  , mkExtNF  dExp ['7','n','f'] "nf.experimental.7nf" "7NF" "Observer-Separable Fact Normal Form" .experimental .at_rest
  , mkExtNF  dExp ['b','e','l','l'] "nf.experimental.bell_contextuality" "BellCNF" "Bell Contextuality Observer Contract" .experimental .at_rest
  , mkExtNF  dExp ['g','a','u','g','e'] "nf.experimental.gauge" "XGauge" "Gauge Experimental Extension" .experimental .at_rest
  , mkExtNF  dExp ['g','f','s','p'] "nf.experimental.gauge_fsp" "GAUGE" "Experimental Gauge Predicates (FSP)" .experimental .at_rest
  , mkExtNF  dExp ['q','c','n','f'] "nf.experimental.qm_classical" "QCNF" "Quantum-Classical Experiment Normal Form" .experimental .at_rest .active
  , mkExtNF  dExp ['q','o','n','f'] "nf.experimental.quantum_observer_ontology" "QONF" "Quantum Observer-Ontology Contract" .experimental .at_rest
  , mkExtNF  dProto ['l','l','m','_','t','u','r','n'] "nf.protocol.llm_turn_v1" "LLM-TURN-V1" "Symbol Game LlmTurnPayloadV1 & Immune Gate" .protocol .in_motion .active
  ]

theorem all_contracts_count_92 : allContracts.length = 92 := rfl

theorem all_contracts_non_authoritative :
    allB (fun c => !c.certifiedImpliesAuthorized) allContracts = true := rfl

theorem all_contracts_valid_stems :
    allB (fun c => validStem c.stem) allContracts = true := rfl


/-! ============================================================================
    SECTION 19: AXIOM AUDIT (ZERO `Classical.choice`, ZERO `sorry`)
    ============================================================================ -/

#print axioms ExactRat.equiv_trans
#print axioms authority_firewall
#print axioms heath_lossless_join
#print axioms fagin_mvd_lossless_join
#print axioms codd_iff_zaniolo_3nf
#print axioms bcnf_implies_3nf
#print axioms bcnf_implies_eknf
#print axioms eknf_implies_3nf
#print axioms threeNF_implies_2nf
#print axioms fourNF_implies_bcnf
#print axioms etnf_implies_4nf
#print axioms rfnf_implies_etnf
#print axioms sknf_implies_rfnf
#print axioms sixNF_implies_fiveNF
#print axioms dknf_implies_fiveNF
#print axioms dknf_fd_fragment_iff
#print axioms parity_satisfies_all_keys
#print axioms sknf_not_imply_5nf_parity_witness
#print axioms nf2_nest_unnest_pnf
#print axioms wir_bridge_lossless
#print axioms non_destructive_deletion_preserves_extremum
#print axioms destructive_deletion_with_cochain_repairs
#print axioms destructive_deletion_without_cochain_forces_recompute
#print axioms destructive_deletion_with_exhausted_cochain_forces_recompute
#print axioms quantile_within_tolerance_repairs
#print axioms quantile_exceeding_tolerance_forces_recompute
#print axioms gbqnf_exact_witness_repairs
#print axioms mssn_k0_nilpotence
#print axioms rational_quotient_idempotent
#print axioms sign_switch_involutive
#print axioms dhnf_decomposition_unique
#print axioms tsnf_boundary_nilpotence_2simplex
#print axioms bssnf_odd_cycle_obstruction
#print axioms micnf_partition_sum_positive
#print axioms pfnf_preserves_base_identity
#print axioms eqnf_universal_factor_unique
#print axioms coda_mur_refuses_unledgered_loss
#print axioms tbnf_alphabet_size_38
#print axioms mssn_level_neg1_refuses_empty_string
#print axioms asrf_refuses_self_cert
#print axioms llnf_concat_reconstructs_length
#print axioms pdnf_irreflexivity_forces_distinctness
#print axioms pdnf_no_witness_on_subsingleton
#print axioms apnf_indist_is_equivalence
#print axioms rpnf_presentation_leaves_regime_unchanged
#print axioms irnf_sameRay_trans
#print axioms llm_turn_forbids_model_authored_verdict
#print axioms llm_turn_consequential_requires_valid_packet
#print axioms llm_turn_authority_always_none
#print axioms immune_gate_blocks_any_hallucination
#print axioms coverage_exhaustive_even_when_all_rejected
#print axioms sql_student_1nf_fails_3nf
#print axioms sql_student_2nf_reg_fails_3nf
#print axioms sql_student_bcnf_regs_ok
#print axioms unmatched6NFKeys_empty_iff
#print axioms bqnf_additive_insert_agrees_with_recompute
#print axioms all_contracts_count_92
#print axioms all_contracts_non_authoritative
#print axioms all_contracts_valid_stems

end NormalForms
