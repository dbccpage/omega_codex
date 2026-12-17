/-!
  Classical Relational Normal Forms (0NF, 1NF, 2NF, 3NF, EKNF, BCNF, 4NF, 5NF, 6NF, DKNF)
  Constructive Lean 4 Formalization — No Mathlib, No `Classical.choice`, No `sorry`.
-/

namespace ClassicalNF

/-! ## 1. Constructive Finite Attribute-Set Toolkit (Zero External Dependencies) -/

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


/-! ## 2. Contract Metadata & Terminal Routing (`smplx.nf.contract.v0`) -/

inductive CanonicalAction where
  | Preserve
  | Reject
  | Decompose
  | Refuse
  deriving DecidableEq, Repr

structure Quadrilateral where
  qualifiesAsTrueNormalForm : Bool
  schemaDecidable : Bool
  deriving DecidableEq, Repr

inductive Route0NF where
  | AcceptRawCarrier
  | RejectUnparseableCarrier
  | RequireRelationalDeclaration
  deriving DecidableEq, Repr

def Route0NF.toAction : Route0NF → CanonicalAction
  | .AcceptRawCarrier => .Preserve
  | .RejectUnparseableCarrier => .Reject
  | .RequireRelationalDeclaration => .Refuse

inductive Route1NF where
  | Accept
  | RejectNestedCarrier
  | RejectUntypedRepeatedGroup
  deriving DecidableEq, Repr

def Route1NF.toAction : Route1NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectNestedCarrier => .Reject
  | .RejectUntypedRepeatedGroup => .Reject

inductive Route2NF where
  | Accept
  | RejectPartialDependency
  | RequireDecomposition
  deriving DecidableEq, Repr

def Route2NF.toAction : Route2NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectPartialDependency => .Reject
  | .RequireDecomposition => .Decompose

inductive Route3NF where
  | Accept
  | RejectTransitiveDependency
  | RequireDecomposition
  deriving DecidableEq, Repr

def Route3NF.toAction : Route3NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectTransitiveDependency => .Reject
  | .RequireDecomposition => .Decompose

inductive RouteEKNF where
  | Accept
  | RejectElementaryKeyAnomaly
  | RequireDependencyPreservingDecomposition
  deriving DecidableEq, Repr

def RouteEKNF.toAction : RouteEKNF → CanonicalAction
  | .Accept => .Preserve
  | .RejectElementaryKeyAnomaly => .Reject
  | .RequireDependencyPreservingDecomposition => .Decompose

inductive RouteBCNF where
  | Accept
  | RejectNonSuperkeyDeterminant
  | RequireDecomposition
  deriving DecidableEq, Repr

def RouteBCNF.toAction : RouteBCNF → CanonicalAction
  | .Accept => .Preserve
  | .RejectNonSuperkeyDeterminant => .Reject
  | .RequireDecomposition => .Decompose

inductive Route4NF where
  | Accept
  | RejectMultivaluedDependency
  | RequireDecomposition
  deriving DecidableEq, Repr

def Route4NF.toAction : Route4NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectMultivaluedDependency => .Reject
  | .RequireDecomposition => .Decompose

inductive Route5NF where
  | Accept
  | RejectNonKeyJoinDependency
  | RequireProjectionJoinDecomposition
  deriving DecidableEq, Repr

def Route5NF.toAction : Route5NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectNonKeyJoinDependency => .Reject
  | .RequireProjectionJoinDecomposition => .Decompose

inductive Route6NF where
  | Accept
  | RejectNonTrivialJoinDependency
  | RequireIrreducibleFactDecomposition
  deriving DecidableEq, Repr

def Route6NF.toAction : Route6NF → CanonicalAction
  | .Accept => .Preserve
  | .RejectNonTrivialJoinDependency => .Reject
  | .RequireIrreducibleFactDecomposition => .Decompose

inductive RouteDKNF where
  | Accept
  | RejectNonDomainKeyConstraint
  | RequireConstraintRefactoring
  deriving DecidableEq, Repr

def RouteDKNF.toAction : RouteDKNF → CanonicalAction
  | .Accept => .Preserve
  | .RejectNonDomainKeyConstraint => .Reject
  | .RequireConstraintRefactoring => .Decompose


/-! ## 3. 0NF: Raw / Unnormalized Form (`nf.classical.0nf`) -/

structure ParseRule (Carrier Val : Type) where
  parse : Carrier → Option (List Val)

/-- 0NF holds when a declared parse rule reads the raw carrier as a finite collection of values. -/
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

def quad0NF : Quadrilateral := { qualifiesAsTrueNormalForm := false, schemaDecidable := false }


/-! ## 4. Relational Semantics: Tuples, Domains, Keys, FDs, MVDs, JDs -/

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

/-- Functional dependency `X -> Y` on relation `r`. -/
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

/-- Set-semantics invariance: FD satisfaction depends only on tuple membership, never row order. -/
theorem fd_set_invariant {Attr Val : Type} (r1 r2 : Relation Attr Val) (X Y : List Attr)
    (heq : ∀ t, memP t r1 ↔ memP t r2) :
    satisfiesFD r1 X Y ↔ satisfiesFD r2 X Y := by
  constructor
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mpr ht1) ((heq t2).mpr ht2) hX
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mp ht1) ((heq t2).mp ht2) hX

/-- Multivalued dependency `X ->-> Y` on relation `r` over heading `H`. -/
def satisfiesMVD {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 →
    ∃ t3, memP t3 r ∧
      agreeOn X t3 t1 ∧
      agreeOn Y t3 t1 ∧
      agreeOn (diffL H (X ++ Y)) t3 t2

/-- Tuple `t` belongs to the natural join of projections `⋈_{R ∈ comps} π_R(r)`. -/
def inProjJoin {Attr Val : Type}
    (r : Relation Attr Val) (comps : List (List Attr)) (t : Tuple Attr Val) : Prop :=
  ∀ R, memP R comps → ∃ t', memP t' r ∧ agreeOn R t t'

/-- Join dependency `*(comps)` on relation `r` over heading `H` (lossless project-join). -/
def satisfiesJD {Attr Val : Type}
    (H : List Attr) (r : Relation Attr Val) (comps : List (List Attr)) : Prop :=
  ∀ t : Tuple Attr Val, inProjJoin r comps t → ∃ t', memP t' r ∧ agreeOn H t t'

/-- Every FD implies the corresponding MVD. -/
theorem fd_implies_mvd {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr)
    (hfd : satisfiesFD r X Y) : satisfiesMVD H r X Y := by
  intro t1 t2 ht1 ht2 hX
  have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
  refine ⟨t2, ht2, ?_, ?_, fun _ _ => rfl⟩
  · intro a ha; exact (hX a ha).symm
  · intro a ha; exact (hY a ha).symm

/-- **Heath's Theorem (1971)**: If `X -> Y` holds on `r` and `H ⊆ X ∪ Y ∪ Z`,
    the binary decomposition `(X ∪ Y, X ∪ Z)` is lossless. -/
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

/-- **Fagin's Theorem (1977)**: Binary decomposition `(X ∪ Y, X ∪ Z)` (with `Z = H \ (X ∪ Y)`)
    is lossless if and only if the multivalued dependency `X ->-> Y` holds. -/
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


/-! ## 5. Relvar Schema, Superkeys, Candidate Keys, Prime Attributes & FD Closure -/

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

/-- Candidate keys are valid when non-empty, within the heading, and mutually irreducible. -/
def CandidateKeysValid {Attr : Type} (H : List Attr) (keys : List (List Attr)) : Prop :=
  (∃ K, memP K keys) ∧
  (∀ K, memP K keys → subsetP K H) ∧
  (∀ K1 K2, memP K1 keys → memP K2 keys → ¬ properSubsetP K1 K2)

/-- Constructive Armstrong attribute closure over a finite FD cover. -/
def fdClosureStep {Attr : Type} [DecidableEq Attr] : List (FD Attr) → List Attr → List Attr
  | [], acc => acc
  | fd :: rest, acc =>
    let next :=
      match subsetB fd.lhs acc with
      | true => acc ++ fd.rhs
      | false => acc
    fdClosureStep rest next

theorem fdClosureStep_extensive {Attr : Type} [DecidableEq Attr] :
    ∀ (fds : List (FD Attr)) (acc : List Attr), subsetP acc (fdClosureStep fds acc)
  | [], acc => subsetP_refl acc
  | fd :: rest, acc => by
    unfold fdClosureStep
    cases subsetB fd.lhs acc with
    | true =>
      have h1 : subsetP acc (acc ++ fd.rhs) :=
        fun a ha => (memP_append a acc fd.rhs).mpr (Or.inl ha)
      exact subsetP_trans h1 (fdClosureStep_extensive rest (acc ++ fd.rhs))
    | false =>
      exact fdClosureStep_extensive rest acc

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


/-! ## 6. Constructive FD Minimization (for Elementary FDs and EKNF → 3NF) -/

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
        have hnc : ¬ memP z (x :: rest) := fun hm =>
          hm.elim hzx hnr
        have hf : entailsB (removeElem z cur) A = false := hinv z hzcur hnc
        exact mono_false (fun u => entailsB u A) hmono
          (removeElem_mono z (removeElem_subset x cur)) hf
    | false =>
      rw [hd] at hy
      apply prune_minimal_aux entailsB A hmono rest cur _ y hy
      intro z hzcur hnr
      cases decEq z x with
      | isTrue hzx =>
        rw [hzx]
        exact hd
      | isFalse hzx =>
        exact hinv z hzcur (fun hm => hm.elim hzx hnr)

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


/-! ## 7. Normal Form Definitions: 1NF, 2NF, 3NF, EKNF, BCNF -/

/-- **1NF (`nf.classical.1nf`)**: Scalar domains, valid non-empty candidate keys. -/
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

def route1NF {Attr Val : Type} (S : RelvarSchema Attr Val) : Route1NF :=
  if anyB (fun a => match (S.domainOf a).kind with | .relationValued => true | _ => false) S.heading then
    .RejectNestedCarrier
  else if anyB (fun a => match (S.domainOf a).kind with | .repeatingGroup => true | _ => false) S.heading then
    .RejectUntypedRepeatedGroup
  else
    .Accept

/-- **2NF (`nf.classical.2nf`)**: 1NF + no non-prime attribute depends on a proper subset of a candidate key. -/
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
    {S : RelvarSchema Attr Val} (h : Is2NF S) : Is1NF S :=
  h.base1NF

/-- **3NF — Codd's Transitive-Dependence Statement (`nf.classical.3nf`)**. -/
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

/-- **3NF — Zaniolo's Superkey-or-Prime Statement (`nf.classical.3nf`)**. -/
structure Is3NF_Zaniolo {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  superkeyOrPrime :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X ∨ isPrime S.candidateKeys A

/-- Executable Lean checker `is_3nf_compliant` (Zaniolo condition on caller-supplied non-trivial single-RHS FDs). -/
def is_3nf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialSingleFDs : List (SingleFD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => isPrimeB candidateKeys fd.rhs) nonTrivialSingleFDs

/-- Executable Lean checker `is_3nf_compliant_fds` (general multi-attribute RHS FDs). -/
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

/-- **Zaniolo (1982) Equivalence (`3nf.zaniolo_membership`)**:
    When candidate keys syntactically determine the heading under `S.fds`,
    Codd's 3NF and Zaniolo's 3NF define the exact same class of schemas. -/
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

/-- **EKNF (`nf.classical.eknf`)**: Elementary FDs, elementary keys, and elementary-key attributes. -/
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

/-- Executable checker for EKNF on caller-supplied elementary FDs and elementary keys. -/
def is_eknf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys elementaryKeys : List (List Attr))
    (elementaryFDs : List (SingleFD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => isPrimeB elementaryKeys fd.rhs) elementaryFDs

/-- **BCNF (`nf.classical.bcnf`)** — Syntactic (FD-closure) formulation. -/
structure IsBCNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfCond :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X

/-- Executable Lean checker `is_bcnf_compliant` on a caller-supplied list of non-trivial FDs. -/
def is_bcnf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd => isSuperkeyB candidateKeys fd.lhs) nonTrivialFDs

/-- **Contract Proof Obligation (`nf.classical.bcnf`)**:
    A list passing `is_bcnf_compliant` also passes `is_3nf_compliant_fds`. -/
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

/-- **Contract Proof Obligation (`eknf.subsumption_of_3nf`, part 1)**: BCNF implies EKNF. -/
theorem bcnf_implies_eknf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsBCNF S) : IsEKNF S := by
  refine ⟨h.base1NF, ?_⟩
  intro X A hXH hAH ⟨hAnX, hdep, _⟩
  exact Or.inl (h.bcnfCond X A hXH hAH hAnX hdep)

/-- **Contract Proof Obligation (`eknf.subsumption_of_3nf`, part 2)**: EKNF implies 3NF (constructively). -/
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
    | inl ⟨K, hK, hKY⟩ =>
      exact Or.inl ⟨K, hK, subsetP_trans hKY hYX⟩
    | inr ⟨K, ⟨hK, _⟩, hAK⟩ =>
      exact Or.inr ⟨K, hK, hAK⟩


/-! ## 8. Semantic Higher Normal Forms: BCNF (Sem), 4NF, 5NF, 6NF, DKNF -/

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

def JDImpliedByKeys {Attr Val : Type}
    (S : RelvarSchema Attr Val) (jd : JD Attr) : Prop :=
  ∀ r, satisfiesDomains S r → satisfiesKeys S r → satisfiesJD S.heading r jd.comps

/-- Semantic BCNF: every semantically implied non-trivial FD has a superkey determinant. -/
structure IsBCNF_Sem {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfSemCond :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ subsetP Y X →
      SemEntailsFD S X Y →
      isSuperkey S.candidateKeys X

/-- **4NF (`nf.classical.4nf`)**: every non-trivial implied MVD has a superkey determinant. -/
structure Is4NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  mvdSuperkey :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ IsTrivialMVD S.heading X Y →
      SemEntailsMVD S X Y →
      isSuperkey S.candidateKeys X

/-- **5NF (`nf.classical.5nf`)**: every non-trivial implied JD is logically implied by candidate keys. -/
structure Is5NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  jdImplied :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      SemEntailsJD S jd →
      JDImpliedByKeys S jd

/-- **SKNF screen (`nf.classical.5nf`)**: every JD component contains a candidate key (strictly weaker than 5NF). -/
def isSKNF_JD {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  allB (fun R => isSuperkeyB candidateKeys R) jd.comps

/-- **6NF (`nf.classical.6nf`)**: every implied JD is trivial. -/
structure Is6NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  onlyTrivialJD :
    ∀ jd : JD Attr, SemEntailsJD S jd → IsTrivialJD S.heading jd

/-- **DKNF (`nf.classical.dknf`)**: every schema constraint follows from domain and key constraints alone. -/
structure IsDKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  allConstraintsFromDomainKey :
    ∀ P : Relation Attr Val → Prop,
      (∀ r, isLegalInstance S r → P r) →
      (∀ r, satisfiesDomains S r → satisfiesKeys S r → P r)

def quadDKNF : Quadrilateral := { qualifiesAsTrueNormalForm := false, schemaDecidable := false }

/-- Decidable DKNF fragment (`nf.classical.dknf`): FD-only constraints reduce to 1NF + BCNF. -/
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


/-! ## 9. Higher Hierarchy Proofs: 6NF → 5NF, DKNF → 5NF, 5NF → 4NF, 4NF → BCNF -/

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

/-- Non-degenerate scalar domains: each attribute domain contains at least two distinct values. -/
structure NonDegenerateDomains {Attr Val : Type} (S : RelvarSchema Attr Val) where
  v0 : Attr → Val
  v1 : Attr → Val
  distinct : ∀ a, memP a S.heading → v0 a ≠ v1 a
  admits0 : ∀ a, memP a S.heading → (S.domainOf a).admits (v0 a)
  admits1 : ∀ a, memP a S.heading → (S.domainOf a).admits (v1 a)

/-- **5NF implies 4NF** (constructively, under non-degenerate scalar domains). -/
theorem fiveNF_implies_fourNF {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (nd : NonDegenerateDomains S) (h5 : Is5NF S) : Is4NF S := by
  refine ⟨h5.base1NF, ?_⟩
  intro X Y hXH hYH hntMVD hmvd
  cases hsk : isSuperkeyB S.candidateKeys X with
  | true => exact (isSuperkeyB_eq_true_iff S.candidateKeys X).mp hsk
  | false =>
    have hnsk : ¬ isSuperkey S.candidateKeys X := fun h =>
      Bool.noConfusion (hsk.symm.trans ((isSuperkeyB_eq_true_iff S.candidateKeys X).mpr h))
    have hNotYX : ¬ subsetP Y X := fun h => hntMVD (Or.inl h)
    have hNotHXY : ¬ subsetP S.heading (X ++ Y) := fun h => hntMVD (Or.inr h)
    let Z := diffL S.heading (X ++ Y)
    let jd : JD Attr := ⟨[X ++ Y, X ++ Z]⟩
    have hJDent : SemEntailsJD S jd := fun r hr =>
      (fagin_mvd_lossless_join S.heading X Y r hXH hYH).mp (hmvd r hr)
    have hJDnt : ¬ IsTrivialJD S.heading jd := by
      intro ⟨R, hR, hHR⟩
      cases hR with
      | inl hR1 =>
        rw [hR1] at hHR
        exact hNotHXY hHR
      | inr hRrest =>
        cases hRrest with
        | inl hR2 =>
          rw [hR2] at hHR
          match exists_not_mem_of_not_subsetP Y X hNotYX with
          | ⟨y, hyY, hnyX⟩ =>
            have hyH : memP y S.heading := hYH y hyY
            cases (memP_append y X Z).mp (hHR y hyH) with
            | inl hyX => exact hnyX hyX
            | inr hyZ =>
              exact ((memP_diffL y S.heading (X ++ Y)).mp hyZ).2
                ((memP_append y X Y).mpr (Or.inr hyY))
        | inr hnil => exact False.elim hnil
    have hImpKeys : JDImpliedByKeys S jd := h5.jdImplied jd hJDnt hJDent
    -- Construct the 2-tuple witness relation separating `X` from `H \ X`.
    let t1 : Tuple Attr Val := nd.v0
    let t2 : Tuple Attr Val := fun a =>
      match memB a X with
      | true => nd.v0 a
      | false => nd.v1 a
    let r : Relation Attr Val := [t1, t2]
    have hDom : satisfiesDomains S r := by
      intro t ht a haH
      cases ht with
      | inl ht1 =>
        rw [ht1]
        exact nd.admits0 a haH
      | inr htrest =>
        cases htrest with
        | inl ht2 =>
          rw [ht2]
          dsimp [t2]
          cases memB a X with
          | true => exact nd.admits0 a haH
          | false => exact nd.admits1 a haH
        | inr hnil => exact False.elim hnil
    have hKeys : satisfiesKeys S r := by
      intro K hK u1 u2 hu1 hu2 hAgK
      have hKH : subsetP K S.heading := h5.base1NF.keysValid.2.1 K hK
      have hNotKX : ¬ subsetP K X := fun hsub => hnsk ⟨K, hK, hsub⟩
      match exists_not_mem_of_not_subsetP K X hNotKX with
      | ⟨k, hkK, hnkX⟩ =>
        have hkH : memP k S.heading := hKH k hkK
        have hkm : memB k X = false := by
          cases hm : memB k X with
          | false => rfl
          | true => exact False.elim (hnkX ((memB_eq_true_iff k X).mp hm))
        have ht12 : t1 k ≠ t2 k := by
          dsimp [t1, t2]
          rw [hkm]
          exact nd.distinct k hkH
        cases hu1 with
        | inl heq1 =>
          rw [heq1] at hAgK ⊢
          cases hu2 with
          | inl heq2 => rw [heq2]; exact fun _ _ => rfl
          | inr hu2r =>
            cases hu2r with
            | inl heq2 =>
              rw [heq2] at hAgK
              exact False.elim (ht12 (hAgK k hkK))
            | inr hnil => exact False.elim hnil
        | inr hu1r =>
          cases hu1r with
          | inl heq1 =>
            rw [heq1] at hAgK ⊢
            cases hu2 with
            | inl heq2 =>
              rw [heq2] at hAgK
              exact False.elim (ht12 (hAgK k hkK).symm)
            | inr hu2r =>
              cases hu2r with
              | inl heq2 => rw [heq2]; exact fun _ _ => rfl
              | inr hnil => exact False.elim hnil
          | inr hnil => exact False.elim hnil
    have hrJD : satisfiesJD S.heading r jd.comps := hImpKeys r hDom hKeys
    have hrMVD : satisfiesMVD S.heading r X Y :=
      (fagin_mvd_lossless_join S.heading X Y r hXH hYH).mpr hrJD
    have hAgX12 : agreeOn X t1 t2 := by
      intro a haX
      dsimp [t1, t2]
      have hm : memB a X = true := (memB_eq_true_iff a X).mpr haX
      rw [hm]
    match hrMVD t1 t2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hAgX12 with
    | ⟨t3, ht3, _, h3Y, h3Z⟩ =>
      cases ht3 with
      | inl ht31 =>
        rw [ht31] at h3Z
        match exists_not_mem_of_not_subsetP S.heading (X ++ Y) hNotHXY with
        | ⟨z, hzH, hnzXY⟩ =>
          have hzZ : memP z Z := (memP_diffL z S.heading (X ++ Y)).mpr ⟨hzH, hnzXY⟩
          have hnzX : ¬ memP z X := fun h => hnzXY ((memP_append z X Y).mpr (Or.inl h))
          have hzm : memB z X = false := by
            cases hm : memB z X with
            | false => rfl
            | true => exact False.elim (hnzX ((memB_eq_true_iff z X).mp hm))
          have heq := h3Z z hzZ
          dsimp [t1, t2] at heq
          rw [hzm] at heq
          exact False.elim (nd.distinct z hzH heq)
      | inr ht3r =>
        cases ht3r with
        | inl ht32 =>
          rw [ht32] at h3Y
          match exists_not_mem_of_not_subsetP Y X hNotYX with
          | ⟨y, hyY, hnyX⟩ =>
            have hyH : memP y S.heading := hYH y hyY
            have hym : memB y X = false := by
              cases hm : memB y X with
              | false => rfl
              | true => exact False.elim (hnyX ((memB_eq_true_iff y X).mp hm))
            have heq := h3Y y hyY
            dsimp [t1, t2] at heq
            rw [hym] at heq
            exact False.elim (nd.distinct y hyH heq.symm)
        | inr hnil => exact False.elim hnil

/-- **4NF implies semantic BCNF** (when `candidateKeys` is complete for semantic superkeys). -/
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


/-! ## 10. Verified Constructive Counterexamples from the Contracts -/

/-- BCNF preservation counterexample (`nf.classical.bcnf`): `(S, J, T)` with `SJ -> T`, `T -> J`. -/
def sjtKeys : List (List String) := [["S", "J"], ["S", "T"]]
def sjtFDs : List (FD String) := [⟨["S", "J"], ["T"]⟩, ⟨["T"], ["J"]⟩]

theorem sjt_is_3nf : is_3nf_compliant_fds sjtKeys sjtFDs = true := rfl
theorem sjt_not_bcnf : is_bcnf_compliant sjtKeys sjtFDs = false := rfl

/-- Darwen–Date–Fagin (2012 Theorem 6.1) 4-tuple parity witness (`nf.classical.5nf`):
    Every component of `*(AB, BC, AC)` is a candidate key (SKNF holds), yet the parity relation
    satisfies all three pairwise keys while its ternary join produces the spurious tuple `(0, 0, 1)`. -/
def parityHeading : List String := ["A", "B", "C"]
def parityKeys : List (List String) := [["A", "B"], ["B", "C"], ["A", "C"]]
def parityJD : JD String := ⟨[["A", "B"], ["B", "C"], ["A", "C"]]⟩

def mkTuple3 (a b c : Bool) : Tuple String Bool
  | "A" => a
  | "B" => b
  | "C" => c
  | _ => false

def parityRel : Relation String Bool :=
  [ mkTuple3 false false false
  , mkTuple3 false true  true
  , mkTuple3 true  false true
  , mkTuple3 true  true  false ]

def spuriousTuple : Tuple String Bool := mkTuple3 false false true

theorem parity_satisfies_sknf : isSKNF_JD parityKeys parityJD = true := rfl

theorem parity_satisfies_all_keys :
    ∀ K, memP K parityKeys → satisfiesFD parityRel K parityHeading := by
  intro K hK
  cases hK with
  | inl hAB =>
    rw [hAB]
    exact satisfiesFDB_sound parityRel ["A", "B"] parityHeading rfl
  | inr hrest =>
    cases hrest with
    | inl hBC =>
      rw [hBC]
      exact satisfiesFDB_sound parityRel ["B", "C"] parityHeading rfl
    | inr hrest2 =>
      cases hrest2 with
      | inl hAC =>
        rw [hAC]
        exact satisfiesFDB_sound parityRel ["A", "C"] parityHeading rfl
      | inr hnil => exact False.elim hnil

theorem spurious_in_ternary_join : inProjJoin parityRel parityJD.comps spuriousTuple := by
  intro R hR
  cases hR with
  | inl hAB =>
    rw [hAB]
    exact ⟨mkTuple3 false false false, Or.inl rfl,
      (agreeOnB_eq_true_iff ["A", "B"] spuriousTuple (mkTuple3 false false false)).mp rfl⟩
  | inr hrest =>
    cases hrest with
    | inl hBC =>
      rw [hBC]
      exact ⟨mkTuple3 true false true, Or.inr (Or.inr (Or.inl rfl)),
        (agreeOnB_eq_true_iff ["B", "C"] spuriousTuple (mkTuple3 true false true)).mp rfl⟩
    | inr hrest2 =>
      cases hrest2 with
      | inl hAC =>
        rw [hAC]
        exact ⟨mkTuple3 false true true, Or.inr (Or.inl rfl),
          (agreeOnB_eq_true_iff ["A", "C"] spuriousTuple (mkTuple3 false true true)).mp rfl⟩
      | inr hnil => exact False.elim hnil

theorem sknf_not_imply_5nf_parity_witness :
    ¬ satisfiesJD parityHeading parityRel parityJD.comps := by
  intro hjd
  match hjd spuriousTuple spurious_in_ternary_join with
  | ⟨t', ht', hag⟩ =>
    cases ht' with
    | inl h1 =>
      rw [h1] at hag
      exact Bool.noConfusion (hag "C" (Or.inr (Or.inr (Or.inl rfl))))
    | inr hr1 =>
      cases hr1 with
      | inl h2 =>
        rw [h2] at hag
        exact Bool.noConfusion (hag "B" (Or.inr (Or.inl rfl)))
      | inr hr2 =>
        cases hr2 with
        | inl h3 =>
          rw [h3] at hag
          exact Bool.noConfusion (hag "A" (Or.inl rfl))
        | inr hr3 =>
          cases hr3 with
          | inl h4 =>
            rw [h4] at hag
            exact Bool.noConfusion (hag "A" (Or.inl rfl))
          | inr hnil => exact False.elim hnil


/-! ## 11. Axiom Audit (Verify Zero `Classical.choice` Dependency) -/

#print axioms heath_lossless_join
#print axioms fagin_mvd_lossless_join
#print axioms codd_iff_zaniolo_3nf
#print axioms bcnf_implies_3nf
#print axioms bcnf_implies_eknf
#print axioms eknf_implies_3nf
#print axioms threeNF_implies_2nf
#print axioms fourNF_implies_bcnf
#print axioms fiveNF_implies_fourNF
#print axioms sixNF_implies_fiveNF
#print axioms dknf_implies_fiveNF
#print axioms sknf_not_imply_5nf_parity_witness

end ClassicalNF
