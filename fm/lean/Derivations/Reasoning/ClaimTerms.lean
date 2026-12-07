/-!
# A claim is a node with terms and a receipt (Milestone 10.1)

Layer: operational specification of a check, not a performed witnessing.

A claim the engine emits is a node of the same shape as a `dag/derivation_dag.json`
node: a bucket, the list `holdsOn` of terms it holds on, and an optional receipt
digest (the record of what was checked). Terms are named in a catalog that maps each
term to the node that supplies it, and `supplies_terms` links run from a provider to
the node that holds on its term. This module states the terms part of the DAG
validator (`checks_g03::validate`) as a Boolean check `nodeOk` and proves:

* `splice_ok_iff`: if the base book passes and no new link ends at a base node, the
  spliced book passes exactly when every new claim passes. Checking a claim is local:
  the engine re-checks only what it adds.
* `splice_base_preserved`: under the same side condition every base node still passes.
* `edge_into_base_breaks`: without the side condition a passing base and a passing
  claim can splice into a failing book (a decided counterexample).
* Fixtures decided by kernel evaluation: an accepted claim, and refusals for an unknown
  term, a missing link, an extra link, a derived claim with no receipt, a claim with no
  terms, and an owed claim leaning on an imagined provider.

The Rust replay is `code/rust/checks/checks_g03/src/claim_terms.rs`, which splices real
engine claims into the canonical DAG and runs the full validator.

Terms used: `S0_lean_core_host` (Lean 4 core, `decide` kernel evaluation). Not
claimed: that `nodeOk` covers every validator rule (it covers the terms rules only:
resolution, provider bucket, exact correspondence of required providers and links,
receipt on derived claims); nothing about whether a claim's statement is true.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.ClaimTerms

inductive Bucket where
  | derived
  | owed
  | imagined
  deriving DecidableEq, Repr

structure Node where
  id : Nat
  bucket : Bucket
  holdsOn : List Nat
  receipt : Option Nat
  deriving Repr

/-- A `supplies_terms` link from provider `src` to the node `dst` holding on its term. -/
structure Link where
  src : Nat
  dst : Nat
  deriving Repr

structure Book where
  nodes : List Node
  catalog : List (Nat × Nat)
  links : List Link

/-- The node that supplies term `t`. -/
def provider (b : Book) (t : Nat) : Option Nat :=
  (b.catalog.find? (fun e => e.1 == t)).map (·.2)

def bucketOf (b : Book) (p : Nat) : Option Bucket :=
  (b.nodes.find? (fun m => m.id == p)).map (·.bucket)

/-- A provider must be a node; a non-imagined claim may lean only on an owed provider. -/
def bucketOk (b : Book) (n : Node) (p : Nat) : Bool :=
  match bucketOf b p with
  | none => false
  | some k => n.bucket == .imagined || k == .owed

def providers (b : Book) (n : Node) : List Nat := n.holdsOn.filterMap (provider b)

/-- Links are owed only from owed providers other than the claim itself; an imagined
provider supplies its term to an imagined claim with no link (as in the validator). -/
def isOwed (b : Book) (p : Nat) : Bool := bucketOf b p == some .owed

def required (b : Book) (n : Node) : List Nat :=
  (providers b n).filter (fun p => p != n.id && isOwed b p)

def incoming (b : Book) (n : Node) : List Nat :=
  (b.links.filter (fun l => l.dst == n.id)).map (·.src)

def sameSet (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def nodeOk (b : Book) (n : Node) : Bool :=
  !n.holdsOn.isEmpty &&
  (n.bucket != .derived || n.receipt.isSome) &&
  n.holdsOn.all (fun t => (provider b t).isSome) &&
  (providers b n).all (bucketOk b n) &&
  sameSet (required b n) (incoming b n)

def bookOk (b : Book) : Bool := b.nodes.all (nodeOk b)

/-- Add claims and their links; the catalog is not changed. -/
def splice (b : Book) (newNodes : List Node) (newLinks : List Link) : Book :=
  { nodes := b.nodes ++ newNodes, catalog := b.catalog, links := b.links ++ newLinks }

/-! ## Locality of the check -/

theorem bucketOf_splice (b : Book) (ns : List Node) (ls : List Link) (p : Nat) (k : Bucket)
    (h : bucketOf b p = some k) : bucketOf (splice b ns ls) p = some k := by
  unfold bucketOf at *
  simp only [splice, List.find?_append]
  cases hf : b.nodes.find? (fun m => m.id == p) with
  | none => rw [hf] at h; cases h
  | some m => rw [hf] at h; simpa using h

theorem bucketOk_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node) (p : Nat)
    (h : bucketOk b n p = true) : bucketOk (splice b ns ls) n p = true := by
  unfold bucketOk at *
  cases hb : bucketOf b p with
  | none => rw [hb] at h; cases h
  | some k => rw [hb] at h; rw [bucketOf_splice b ns ls p k hb]; exact h

theorem filter_dst_nil (ls : List Link) (d : Nat) (hl : ∀ l ∈ ls, l.dst ≠ d) :
    ls.filter (fun l => l.dst == d) = [] := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      have hne : (l.dst == d) = false := by
        cases h : l.dst == d with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp h) (hl l (List.Mem.head rest))
      rw [List.filter_cons, hne]
      exact ih (fun l' hm => hl l' (List.Mem.tail l hm))

theorem incoming_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node)
    (hl : ∀ l ∈ ls, l.dst ≠ n.id) : incoming (splice b ns ls) n = incoming b n := by
  unfold incoming
  simp only [splice, List.filter_append, List.map_append]
  rw [filter_dst_nil ls n.id hl, List.map_nil, List.append_nil]

theorem nodeOk_splice (b : Book) (ns : List Node) (ls : List Link) (n : Node)
    (hl : ∀ l ∈ ls, l.dst ≠ n.id) (h : nodeOk b n = true) :
    nodeOk (splice b ns ls) n = true := by
  have hp : providers (splice b ns ls) n = providers b n := rfl
  have hv : provider (splice b ns ls) = provider b := rfl
  unfold nodeOk at *
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hr : required (splice b ns ls) n = required b n := by
    unfold required
    rw [hp]
    apply List.filter_congr
    intro p hm
    have hk := h4 p hm
    unfold bucketOk at hk
    cases hb : bucketOf b p with
    | none => rw [hb] at hk; cases hk
    | some k => unfold isOwed; rw [bucketOf_splice b ns ls p k hb, hb]
  rw [hp, hr, hv, incoming_splice b ns ls n hl]
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun p hm => bucketOk_splice b ns ls n p (h4 p hm)⟩, h5⟩

/-- Every base node still passes when no new link ends at a base node. -/
theorem splice_base_preserved (b : Book) (ns : List Node) (ls : List Link)
    (hb : bookOk b = true) (hl : ∀ l ∈ ls, ∀ m ∈ b.nodes, l.dst ≠ m.id) :
    ∀ m ∈ b.nodes, nodeOk (splice b ns ls) m = true := by
  intro m hm
  unfold bookOk at hb
  rw [List.all_eq_true] at hb
  exact nodeOk_splice b ns ls m (fun l hl' => hl l hl' m hm) (hb m hm)

/-- Checking a claim is local: the spliced book passes exactly when the new claims pass. -/
theorem splice_ok_iff (b : Book) (ns : List Node) (ls : List Link)
    (hb : bookOk b = true) (hl : ∀ l ∈ ls, ∀ m ∈ b.nodes, l.dst ≠ m.id) :
    bookOk (splice b ns ls) = ns.all (nodeOk (splice b ns ls)) := by
  have base := splice_base_preserved b ns ls hb hl
  unfold bookOk
  show (b.nodes ++ ns).all (nodeOk (splice b ns ls)) = ns.all (nodeOk (splice b ns ls))
  rw [List.all_append]
  have : b.nodes.all (nodeOk (splice b ns ls)) = true := List.all_eq_true.mpr base
  rw [this, Bool.true_and]

/-! ## Fixtures -/

/-- Base: node 1 is the owed host supplying term 100; node 2 is derived on it. -/
def base : Book :=
  { nodes := [⟨1, .owed, [100], none⟩, ⟨2, .derived, [100], some 7⟩]
    catalog := [(100, 1), (200, 9)]
    links := [⟨1, 2⟩] }

theorem base_ok : bookOk base = true := by decide

def claim : Node := ⟨3, .derived, [100], some 42⟩

theorem claim_accepted : bookOk (splice base [claim] [⟨1, 3⟩]) = true := by decide

theorem unknown_term_refused :
    bookOk (splice base [⟨3, .derived, [100, 300], some 42⟩] [⟨1, 3⟩]) = false := by decide

theorem missing_link_refused : bookOk (splice base [claim] []) = false := by decide

theorem extra_link_refused :
    bookOk (splice base [claim] [⟨1, 3⟩, ⟨2, 3⟩]) = false := by decide

theorem derived_without_receipt_refused :
    bookOk (splice base [⟨3, .derived, [100], none⟩] [⟨1, 3⟩]) = false := by decide

theorem no_terms_refused : bookOk (splice base [⟨3, .owed, [], none⟩] []) = false := by decide

/-- Term 200 is catalogued to node 9, which is absent; node 4 is imagined and supplies 400. -/
def withImagined : Book :=
  { nodes := base.nodes ++ [⟨4, .imagined, [100], none⟩]
    catalog := base.catalog ++ [(400, 4)]
    links := base.links ++ [⟨1, 4⟩] }

theorem withImagined_ok : bookOk withImagined = true := by decide

theorem owed_on_imagined_refused :
    bookOk (splice withImagined [⟨3, .owed, [400], none⟩] [⟨4, 3⟩]) = false := by decide

/-- An imagined provider owes no link: the imagined claim passes without one, and an
added link from the imagined provider is refused. -/
theorem imagined_on_imagined_accepted :
    bookOk (splice withImagined [⟨3, .imagined, [400], none⟩] []) = true ∧
    bookOk (splice withImagined [⟨3, .imagined, [400], none⟩] [⟨4, 3⟩]) = false := by decide

theorem absent_provider_refused :
    bookOk (splice base [⟨3, .owed, [200], none⟩] [⟨9, 3⟩]) = false := by decide

/-- The side condition of `splice_ok_iff` is needed: a passing claim whose extra link
ends at base node 2 breaks node 2. -/
theorem edge_into_base_breaks :
    bookOk base = true ∧
    nodeOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) claim = true ∧
    bookOk (splice base [claim] [⟨1, 3⟩, ⟨3, 2⟩]) = false := by decide

end OmegaCodex.Reasoning.ClaimTerms
