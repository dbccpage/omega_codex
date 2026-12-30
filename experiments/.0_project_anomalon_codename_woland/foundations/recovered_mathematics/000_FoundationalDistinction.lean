import Init

/-!
# 000 — Foundational distinction

Recovered from the Anomalon foundations corpus
(`experiments/.0_project_anomalon_codename_woland/foundations/`):

* `foundations_v2.md`, Investigation 000 and its review rounds (D1a, D1b, CM3).
* `foundations_v3.1.md`, Foundations III (FL001, FL002, FL005, FL015;
  CM-L001, CM-L003).
* `foundations_v3.md`, Investigation 018 (F353 generative-invariant machinery).

Status: PROVED unless marked otherwise in RECOVERY_LEDGER.md.

Existing Aleph correspondence (dedup, not re-proved here): the apartness
vocabulary parallels `fm/lean/Aleph/0.0.1.2.0.Apartness.lean`; the
`FiberConstant` family is owned by `fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`
and `fm/lean/Aleph/WitnessedDifference/Descent.lean`.  This file is
deliberately self-contained (Lean 4 core only) so the recovered layer carries
no Aleph import.

AuthorityEffect: None.  No `sorry`, no new axioms, no `native_decide`.
-/

namespace Anomalon.Recovered

/-! ## Shared vocabulary -/

/-- Binary relations on a carrier. -/
abbrev Rel (α : Type u) := α → α → Prop

/-- Symmetry. -/
def Symmetric {α : Type u} (r : Rel α) : Prop := ∀ x y, r x y → r y x

/-- Irreflexivity. -/
def Irreflexive {α : Type u} (r : Rel α) : Prop := ∀ x, ¬ r x x

/-- Transitivity (kept local: no Mathlib). -/
def Transitive {α : Type u} (r : Rel α) : Prop := ∀ ⦃x y z⦄, r x y → r y z → r x z

/-- Cotransitivity (apartness comparison). -/
def Cotransitive {α : Type u} (r : Rel α) : Prop :=
  ∀ x y z, r x z → r x y ∨ r y z

/-- Indistinguishability induced by an apartness. -/
def Indist {α : Type u} (r : Rel α) : Rel α := fun x y => ¬ r x y

/-- Equivalence-relation predicate. -/
def IsEquivRel {α : Type u} (r : Rel α) : Prop :=
  (∀ x, r x x) ∧ Symmetric r ∧ Transitive r

/-! ## D1a — cotransitive apartness makes indistinguishability an equivalence -/

/-- **D1a** (foundations_v2.md, Investigation 000): irreflexive, symmetric,
cotransitive apartness induces an equivalence on its negation. -/
theorem indist_isEquivRel {α : Type u} {apart : Rel α}
    (hIr : Irreflexive apart) (hSy : Symmetric apart)
    (hCo : Cotransitive apart) : IsEquivRel (Indist apart) := by
  refine ⟨fun x => hIr x, fun x y h => fun h' => h (hSy y x h'), ?_⟩
  intro x y z hxy hyz hxz
  obtain h' | h' := hCo x y z hxz
  · exact hxy h'
  · exact hyz h'

/-! ## D1b — tolerance countermodel -/

/-- The three-world tolerance carrier. -/
inductive World3 where
  | a | b | c
  deriving DecidableEq, Repr

/-- Apartness: only the outer pair is apart. -/
def apart3 : Rel World3 := fun x y => (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a)

theorem apart3_irreflexive : Irreflexive apart3 := by
  intro x h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact World3.noConfusion (h1.symm.trans h2)
  · exact World3.noConfusion (h1.symm.trans h2)

theorem apart3_symmetric : Symmetric apart3 := by
  intro x y h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem apart3_a_indist_b : Indist apart3 .a .b := by
  intro h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact World3.noConfusion h2
  · exact World3.noConfusion h1

theorem apart3_b_indist_c : Indist apart3 .b .c := by
  intro h
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact World3.noConfusion h1
  · exact World3.noConfusion h2

theorem apart3_a_apart_c : apart3 .a .c := Or.inl ⟨rfl, rfl⟩

/-- **D1b**: `Indist` need not be transitive without cotransitivity. -/
theorem indist_not_transitive : ¬ Transitive (Indist apart3) :=
  fun h => (h apart3_a_indist_b apart3_b_indist_c) apart3_a_apart_c

/-- A later-admitted predicate separating an indistinguishable pair. -/
def laterPredicate : World3 → Bool
  | .a => false
  | .b => true
  | .c => false

/-- **D1b / CM1 / CM3**: relative indistinguishability does not preserve a
newly admitted predicate; absence of an apartness witness is not identity. -/
theorem indist_does_not_preserve_new_predicate :
    Indist apart3 .a .b ∧ laterPredicate .a ≠ laterPredicate .b :=
  ⟨apart3_a_indist_b, by decide⟩

/-- **CM3**: observational indistinguishability is not identity. -/
theorem indist_neq_identity :
    ∃ (p : World3 → Bool), Indist apart3 .a .b ∧ p .a ≠ p .b :=
  ⟨laterPredicate, indist_does_not_preserve_new_predicate⟩

/-! ## FL015 — same-orbit indistinguishability -/

/-- Orbit application (local, avoids `Function.iterate` API). -/
def orbitAt {X : Type u} (σ : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => orbitAt σ n (σ x)

/-- **FL015** (foundations_v3.1.md, Review 2; corrects the withdrawn
universal automorphism claim of FL002): a label invariant under a map is
constant along the whole orbit. -/
theorem orbit_labels_equal {X : Type u} {β : Type v} (L : X → β)
    (σ : X → X) (hL : ∀ x, L (σ x) = L x) (x : X) (n : Nat) :
    L (orbitAt σ n x) = L x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [orbitAt, ih, hL]

/-! ## FL001 — bearerless retention -/

/-- **FL001** (CM-L001): each XOR share alone leaves both bit values
possible (with the other share free); the capability lives in the composite
channel, not in a bearer. -/
theorem xor_share_single_leaves_both (v : Bool) :
    ∃ x₁ x₂ r₁ r₂ : Bool, x₁ ≠ x₂ ∧ (x₁ ^^ r₁) = v ∧ (x₂ ^^ r₂) = v := by
  cases v
  · exact ⟨false, true, false, true, by decide, by decide, by decide⟩
  · exact ⟨true, false, false, true, by decide, by decide, by decide⟩

theorem xor_shares_determine (r x : Bool) : (r ^^ (x ^^ r)) = x := by
  cases r <;> cases x <;> rfl

/-- The relay chain of CM-L001: the message travels as `m`, `!m`, `m`; no
bearer persists and the middle hop inverts every token. -/
def relayChain (m : Bool) : Bool × Bool × Bool := (m, !m, m)

theorem relay_composite_is_identity (m : Bool) : (relayChain m).2.2 = m := rfl

/-! ## FL002 — separations: exact witnesses -/

/-- **FL002 (witness 1)**: state change without response. -/
theorem state_change_without_response :
    ∃ (step : Bool → Bool) (out : Bool → Bool),
      step ≠ (id : Bool → Bool) ∧ ∀ s, out (step s) = out s := by
  refine ⟨fun s => !s, fun _ => true, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (congrFun h true)
  · intro s; rfl

/-- **FL002 / CM-L003 (witness 2)**: adaptation without retention — a lookup
table matches a demand family on every input under warrant `false` and on no
input after the warrant flips. -/
def flipDemand (w x y : Bool) : Bool := (x == y) ^^ w

theorem adaptation_without_retention :
    (∀ x y, ((x == y) : Bool) = flipDemand false x y) ∧
    (∀ x y, ((x == y) : Bool) ≠ flipDemand true x y) := by
  constructor
  · intro x y; simp [flipDemand]
  · intro x y; cases x <;> cases y <;> simp [flipDemand]

/-! ## FL005 / F353 — acquisition versus invention -/

/-- Generation under binary constructors from a seed predicate
(F353, generic form). -/
inductive Generated2 {α : Type u} (S : α → Prop) (ops : List (α → α → α)) : α → Prop
  | seed {x : α} (hx : S x) : Generated2 S ops x
  | step2 {op : α → α → α} {x y : α}
      (hop : op ∈ ops) (hx : Generated2 S ops x) (hy : Generated2 S ops y) :
      Generated2 S ops (op x y)

/-- A predicate closed under binary constructors. -/
def Closed2 {α : Type u} (ops : List (α → α → α)) (I : α → Prop) : Prop :=
  ∀ op ∈ ops, ∀ x y, I x → I y → I (op x y)

/-- **F353 (soundness half)**: a closed invariant containing the seeds
contains the whole generated set. -/
theorem generated2_subset_closed {α : Type u} {S : α → Prop}
    {ops : List (α → α → α)} {I : α → Prop}
    (hSeeds : ∀ x, S x → I x) (hClosed : Closed2 ops I) :
    ∀ x, Generated2 S ops x → I x := by
  intro x h
  induction h with
  | seed hx => exact hSeeds _ hx
  | step2 hop _ _ ihx ihy => exact hClosed _ hop _ _ ihx ihy

/-- The mod-2 congruence invariant on natural-number triples. -/
def SameParity (v : Nat × Nat × Nat) : Prop :=
  v.1 % 2 = v.2.1 % 2 ∧ v.2.1 % 2 = v.2.2 % 2

def vecAdd (u v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def vecMul (u v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (u.1 * v.1, u.2.1 * v.2.1, u.2.2 * v.2.2)

theorem par_add (a b c d : Nat) (h : a % 2 = b % 2) (h' : c % 2 = d % 2) :
    (a + c) % 2 = (b + d) % 2 := by
  have e1 : (a + c) % 2 = (a % 2 + c % 2) % 2 := Nat.add_mod _ _ _
  have e2 : (b + d) % 2 = (b % 2 + d % 2) % 2 := Nat.add_mod _ _ _
  rw [e1, e2, h, h']

theorem par_mul (a b c d : Nat) (h : a % 2 = b % 2) (h' : c % 2 = d % 2) :
    (a * c) % 2 = (b * d) % 2 := by
  have e1 : a * c % 2 = (a % 2 * (c % 2)) % 2 := Nat.mul_mod _ _ _
  have e2 : b * d % 2 = (b % 2 * (d % 2)) % 2 := Nat.mul_mod _ _ _
  rw [e1, e2, h, h']

theorem sameParity_add (u v : Nat × Nat × Nat)
    (hu : SameParity u) (hv : SameParity v) : SameParity (vecAdd u v) := by
  obtain ⟨h1, h2⟩ := hu; obtain ⟨h3, h4⟩ := hv
  exact ⟨par_add _ _ _ _ h1 h3, par_add _ _ _ _ h2 h4⟩

theorem sameParity_mul (u v : Nat × Nat × Nat)
    (hu : SameParity u) (hv : SameParity v) : SameParity (vecMul u v) := by
  obtain ⟨h1, h2⟩ := hu; obtain ⟨h3, h4⟩ := hv
  exact ⟨par_mul _ _ _ _ h1 h3, par_mul _ _ _ _ h2 h4⟩

theorem sameParity_zero : SameParity (0, 0, 0) := ⟨by decide, by decide⟩

theorem sameParity_one : SameParity (1, 1, 1) := ⟨by decide, by decide⟩

/-- The three seed points of the FL005 example. -/
def seedSet (v : Nat × Nat × Nat) : Prop :=
  v = (2, 0, 0) ∨ v = (0, 2, 0) ∨ v = (0, 0, 2)

theorem seeds_sameParity (v : Nat × Nat × Nat) (hv : seedSet v) : SameParity v := by
  rcases hv with h | h | h <;> subst h <;> exact ⟨by decide, by decide⟩

def flOps : List ((Nat × Nat × Nat) → (Nat × Nat × Nat) → (Nat × Nat × Nat)) :=
  [vecAdd, vecMul, fun _ _ => (0, 0, 0), fun _ _ => (1, 1, 1)]

theorem flOps_closed : Closed2 flOps SameParity := by
  intro op hop u v hu hv
  simp only [flOps, List.mem_cons, List.not_mem_nil] at hop
  rcases hop with rfl | rfl | rfl | rfl | h
  · exact sameParity_add u v hu hv
  · exact sameParity_mul u v hu hv
  · exact sameParity_zero
  · exact sameParity_one
  · exact h.elim

/-- **FL005** (exact finite proof from Foundations III, Investigation 1):
`(0, 1, 0)` is not generated from the even seeds by addition,
multiplication and the two constant operations.  Acquiring it requires an
*invention* (e.g. halving `(0, 2, 0)`), which lies outside the admitted
operation set. -/
theorem fl005_invention_not_acquisition :
    ¬ Generated2 seedSet flOps (0, 1, 0) := by
  intro h
  have hI : SameParity (0, 1, 0) :=
    generated2_subset_closed seeds_sameParity flOps_closed _ h
  exact absurd hI.1 (by decide)

end Anomalon.Recovered

#print axioms Anomalon.Recovered.indist_isEquivRel
#print axioms Anomalon.Recovered.indist_not_transitive
#print axioms Anomalon.Recovered.orbit_labels_equal
#print axioms Anomalon.Recovered.xor_shares_determine
#print axioms Anomalon.Recovered.generated2_subset_closed
#print axioms Anomalon.Recovered.fl005_invention_not_acquisition
