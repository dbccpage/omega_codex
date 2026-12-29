import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.«0.0.2.3.0.PrimDiff»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/PrimDiff.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`fm/lean/AnomalonCosmos/U1/19L57G1/PrimDiff.lean` states the same signatures for the declarations it shares with this file. One declaration here carries both sources. The extra declarations in this file are not claims of that other source.
-/
/-!
# Primitive Difference

Candidates for the weakest formal object deserving the name *primitive
difference*, before contexts, profiles, observers, quotients, or repairs
exist.  Self-contained: nothing here imports or assumes the regime model
of the earlier development.

Metatheory used (declared): types, functions, one binary relation symbol
per structure, propositional logic, finite case analysis, plus `funext` and
`propext` for the relation-equality classification theorems
(`bool_irrefl_witness_classification`, `bool_irrefl_nonempty_classification`,
`sym_D2rev_eq_S2`). Pointwise `↔` variants (`*_iff`) avoid both axioms.
No quotient machinery, no context spaces, no state.

Candidate glossary (paper: `paper/primitive_difference.md`):

* A1  — positive apartness datum: a relation with one asserted pair,
        no axioms;
* A1i — A1 plus irreflexivity;
* A2  — witnessed non-identification: witness multiplicities over pairs;
* A3  — non-factorization through a point (= metatheoretic inequality);
* A4  — irreducibility under an admitted operation family;
* A5  — the two-element carriers: oriented `D2` and symmetric `S2`.
-/

set_option autoImplicit false

namespace PrimDiff

/-- Irreflexivity (alias of `Aleph.Relation.Irrefl`). -/
abbrev Irrefl {α : Type} (r : α → α → Prop) : Prop := Aleph.Relation.Irrefl r

/-- Symmetrization of a relation. -/
def Sym {α : Type} (r : α → α → Prop) : α → α → Prop :=
  fun x y => r x y ∨ r y x

/-- Transpose of a relation. -/
def Transpose {α : Type} (r : α → α → Prop) : α → α → Prop :=
  fun x y => r y x

/-! ## A1 versus A3: assertion versus metatheoretic inequality -/

/-- Soundness from irreflexivity (A1i → A3): an irreflexive witnessed
pair is metatheoretically distinct. -/
theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) : a ≠ b :=
  fun he => hi b (he ▸ h)

/-- Countermodel (A1 ⇏ A3): bare assertion is consistent with
metatheoretic identity — the one-point carrier hosts a self-difference. -/
theorem selfdiff_consistent :
    ∃ r : Unit → Unit → Prop, r () () :=
  ⟨fun _ _ => True, trivial⟩

/-- Countermodel (symmetry does not restore soundness): the self-difference
model is symmetric.  Among {no axiom, symmetry, irreflexivity}, only
irreflexivity entails metatheoretic inequality. -/
theorem symm_selfdiff_consistent :
    ∃ r : Unit → Unit → Prop,
      (∀ x y, r x y → r y x) ∧ r () () :=
  ⟨fun _ _ => True, fun _ _ h => h, trivial⟩

/-- Countermodel (A3 ⇏ A1): metatheoretic inequality with an empty
relation — a difference that exists outside the object language is not
thereby admitted inside it. -/
theorem meta_diff_without_assertion :
    ∃ r : Bool → Bool → Prop,
      ¬ r false true ∧ false ≠ true :=
  ⟨fun _ _ => False, id, Bool.noConfusion⟩

/-- A3 stated as non-factorization: the selection of `a` and `b` factors
through the one-point carrier exactly when they are metatheoretically
equal.  Negating this equivalence identifies failure to factor with
inequality of the two endpoints in the host. -/
theorem factors_through_point_iff {α : Type} (a b : α) :
    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b := by
  constructor
  · intro ⟨p, h1, h2⟩
    exact h1.symm.trans h2
  · intro he
    exact ⟨fun _ => a, rfl, he ▸ rfl⟩

/-! ## The one-point bound and the two-element carriers -/

/-- With irreflexivity admitted, no witnessed pair lives on a subsingleton
carrier: at least two distinct elements are necessary. Exactly two are
not forced; see `witnessed_irrefl_on_every_larger_carrier`. -/
theorem no_witness_on_subsingleton {α : Type} [Subsingleton α]
    {r : α → α → Prop} (hi : Irrefl r) (a b : α) : ¬ r a b :=
  fun h => irrefl_witness_ne hi h (Subsingleton.elim a b)

/-- The oriented two-element difference (alias of `Aleph.Relation.directed`). -/
abbrev D2 : Bool → Bool → Prop := Aleph.Relation.directed

/-- The reversed orientation. -/
def D2rev : Bool → Bool → Prop := fun x y => x = true ∧ y = false

/-- The symmetric two-element difference: the symmetrization of `D2`. -/
def S2 : Bool → Bool → Prop := Sym D2

instance (x y : Bool) : Decidable (D2 x y) := by
  unfold D2 Aleph.Relation.directed; infer_instance

instance (x y : Bool) : Decidable (D2rev x y) := by
  unfold D2rev; infer_instance

instance (x y : Bool) : Decidable (S2 x y) := by
  unfold S2 Sym; infer_instance

theorem D2_irrefl : Irrefl D2 := by
  intro x hx
  have h2 := hx.2
  rw [hx.1] at h2
  exact Bool.noConfusion h2

theorem S2_irrefl : Irrefl S2 := by
  intro x hx
  cases hx with
  | inl h => exact D2_irrefl x h
  | inr h => exact D2_irrefl x h

theorem D2_witness : D2 false true := by decide

/-- Initiality of the oriented two-element carrier among pointed witnessed
structures: for every structure with an asserted pair there is exactly one
point-preserving map from `D2`, and it preserves the oriented edge. -/
theorem D2_initial_pointed {α : Type} (r : α → α → Prop) (a b : α)
    (h : r a b) :
    ∃ f : Bool → α,
      (f false = a ∧ f true = b ∧ ∀ x y, D2 x y → r (f x) (f y)) ∧
      ∀ g : Bool → α, g false = a → g true = b →
        ∀ t, g t = f t := by
  refine ⟨fun t => cond t b a, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    have hx : x = false := hxy.1
    have hy : y = true := hxy.2
    subst hx; subst hy
    simpa using h
  · intro g hga hgb t
    cases t with
    | false => exact hga
    | true => exact hgb

/-- Not forced without irreflexivity: the one-point self-difference model
already hosts an asserted pair (see `selfdiff_consistent`), so the
two-element carrier is *false as a necessity* for bare A1. -/
theorem one_point_hosts_bare_witness :
    ∃ r : Unit → Unit → Prop, r () () := selfdiff_consistent

/-- Merely minimal, not unique: a witnessed irreflexive structure exists
on *every* carrier of size at least two (`Fin (n + 2)` for every `n`), so
the two-element carrier is sufficient and minimal but not exhaustive. -/
theorem witnessed_irrefl_on_every_larger_carrier (n : Nat) :
    ∃ r : Fin (n + 2) → Fin (n + 2) → Prop,
      Irrefl r ∧ r ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  refine ⟨fun x y => x = ⟨0, by omega⟩ ∧ y = ⟨1, by omega⟩, ?_,
    ⟨rfl, rfl⟩⟩
  intro x hx
  have h : (⟨0, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ :=
    hx.1.symm.trans hx.2
  have hval : (0 : Nat) = 1 := congrArg Fin.val h
  omega

/-! ## Collapse: pushforward, clash, and the fidelity dichotomy -/

/-- Pushforward of a relation along a map (alias of `Aleph.Relation.Push`). -/
abbrev Push {α β : Type} (r : α → α → Prop) (c : α → β) :
    β → β → Prop :=
  Aleph.Relation.Push r c

/-- A *collapse collision*: some asserted edge has both endpoints
identified by the map.  Stated positively (an existence), in the same
spirit as positive apartness.  A collision is not yet an obstruction:
it becomes one only relative to a protected law (`FidelityObstruction`).
-/
def CollapseCollision {α β : Type} (r : α → α → Prop) (c : α → β) :
    Prop :=
  ∃ u v, r u v ∧ c u = c v

/-- An obstruction is a collision *together with* a protected law the
pushforward violates.  Obstruction is always relative to the protected
property `P`. -/
def FidelityObstruction {α β : Type}
    (P : (β → β → Prop) → Prop) (r : α → α → Prop) (c : α → β) : Prop :=
  CollapseCollision r c ∧ ¬ P (Push r c)

/-- The witness survives every collapse: pushforward preserves the
asserted pair.  The collapsed structure is again a bare-assertion
structure. -/
theorem push_witness {α β : Type} {r : α → α → Prop} {a b : α}
    (h : r a b) (c : α → β) : Push r c (c a) (c b) :=
  ⟨a, b, h, rfl, rfl⟩

/-- Identifying a witnessed pair always produces a collision — with or
without any fidelity commitment. -/
theorem collision_of_identifying_witness {α β : Type}
    {r : α → α → Prop} {a b : α} (h : r a b) {c : α → β}
    (hc : c a = c b) : CollapseCollision r c :=
  ⟨a, b, h, hc⟩

theorem collision_not_irrefl {α β : Type} {r : α → α → Prop}
    {c : α → β} (h : CollapseCollision r c) : ¬ Irrefl (Push r c) := by
  intro hi
  obtain ⟨u, v, huv, hc⟩ := h
  exact hi (c u) ⟨u, v, huv, rfl, hc.symm⟩

/-- Bare assertion: the collision exists, and the collapse nevertheless
remains admissible — the pushforward still carries the asserted pair,
and self-relations are allowed in the bare signature (the one-point
self-difference is a structure, `selfdiff_consistent`). -/
theorem bare_collapse_admissible {α β : Type} {r : α → α → Prop}
    {a b : α} (h : r a b) {c : α → β} (hc : c a = c b) :
    CollapseCollision r c ∧ Push r c (c a) (c b) :=
  ⟨collision_of_identifying_witness h hc, push_witness h c⟩

/-- Without a protected law the collision never rises to obstruction:
the one-point self-difference is a legitimate bare-assertion structure,
so the collided pushforward is admissible in the bare signature.
Boundary: this statement is exactly `selfdiff_consistent`; it contains
no collapse map, pushforward, or fidelity predicate. The statement with
those data is `bare_collapse_admissible`. -/
theorem collapse_unobstructed_without_fidelity :
    ∃ r : Unit → Unit → Prop, r () () := selfdiff_consistent

/-- With irreflexivity protected: the same collision now violates the
protected law in the pushforward — collapse of a witnessed pair is
obstructed *relative to preservation of `Irrefl`*. -/
theorem obstruction_under_irrefl {α β : Type} {r : α → α → Prop}
    {a b : α} (h : r a b) {c : α → β} (hc : c a = c b) :
    FidelityObstruction Irrefl r c :=
  ⟨collision_of_identifying_witness h hc,
   collision_not_irrefl (collision_of_identifying_witness h hc)⟩

/-- Collapse collision is orientation-blind: transposing the relation
changes nothing about which maps collide.  The collision level sees only
the symmetrization of a difference. -/
theorem collision_transpose_invariant {α β : Type} (r : α → α → Prop)
    (c : α → β) :
    CollapseCollision r c ↔ CollapseCollision (Transpose r) c := by
  constructor
  · intro ⟨u, v, huv, hc⟩
    exact ⟨v, u, huv, hc.symm⟩
  · intro ⟨u, v, huv, hc⟩
    exact ⟨v, u, huv, hc.symm⟩

/-- Orientation is real data at the assertion level: the oriented edge and
its reverse are not pointed-isomorphic (no point-preserving map carries
one onto the other), even though `collision_transpose_invariant` makes
them indistinguishable at the collision level. -/
theorem orientation_data_invisible_to_collapse :
    (∀ f : Bool → Bool,
      f false = false → f true = true →
        ¬ (∀ x y, D2 x y ↔ D2rev (f x) (f y))) ∧
    (CollapseCollision D2 (fun _ => ()) ↔
      CollapseCollision D2rev (fun _ => ())) := by
  constructor
  · intro f hf ht hiff
    have h := (hiff false true).mp (by decide)
    rw [hf, ht] at h
    exact absurd h (by decide)
  · constructor
    · intro _
      exact ⟨true, false, by decide, rfl⟩
    · intro _
      exact ⟨false, true, by decide, rfl⟩

/-- Pointwise `↔` classification of two-element witnessed irreflexive relations
(avoids `funext` and `propext`). -/
theorem bool_irrefl_witness_classification_iff (r : Bool → Bool → Prop)
    [inst : ∀ x y, Decidable (r x y)] (hi : Irrefl r)
    (hw : r false true) :
    (∀ x y, r x y ↔ D2 x y) ∨ (∀ x y, r x y ↔ S2 x y) := by
  by_cases hrev : r true false
  · right
    intro x y
    cases x <;> cases y
    · exact ⟨fun h => absurd h (hi false), fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => Or.inl (by decide), fun _ => hw⟩
    · exact ⟨fun _ => Or.inr (by decide), fun _ => hrev⟩
    · exact ⟨fun h => absurd h (hi true), fun h => absurd h (by decide)⟩
  · left
    intro x y
    cases x <;> cases y
    · exact ⟨fun h => absurd h (hi false), fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => hw⟩
    · exact ⟨fun h => absurd h hrev, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (hi true), fun h => absurd h (by decide)⟩

/-- Classification of the two-element witnessed irreflexive relations:
with a decidable relation on `Bool` that is irreflexive and asserts the
designated pair, the relation is exactly `D2` or exactly `S2`.
(Uses `funext` and `propext`; see `bool_irrefl_witness_classification_iff` for
the axiom-free pointwise form.) -/
theorem bool_irrefl_witness_classification (r : Bool → Bool → Prop)
    [inst : ∀ x y, Decidable (r x y)] (hi : Irrefl r)
    (hw : r false true) : r = D2 ∨ r = S2 := by
  rcases bool_irrefl_witness_classification_iff r hi hw with h | h
  · left; funext x y; exact propext (h x y)
  · right; funext x y; exact propext (h x y)

/-- The two minimum realizations are not pointed-isomorphic: no
point-preserving map carries the oriented edge onto the symmetric pair. -/
theorem D2_not_pointed_iso_S2 :
    ∀ f : Bool → Bool, f false = false → f true = true →
      ¬ (∀ x y, D2 x y ↔ S2 (f x) (f y)) := by
  intro f hf ht hiff
  have h := (hiff true false).mpr ?_
  · exact absurd h (by decide)
  · rw [ht, hf]
    exact Or.inr (by decide)

/-- Yet the two minimum realizations have identical collapse-collision
behavior: at the collision level `D2` and `S2` are the same object. -/
theorem D2_S2_collapse_equiv {β : Type} (c : Bool → β) :
    CollapseCollision D2 c ↔ CollapseCollision S2 c := by
  constructor
  · intro ⟨u, v, huv, hc⟩
    exact ⟨u, v, Or.inl huv, hc⟩
  · intro ⟨u, v, huv, hc⟩
    cases huv with
    | inl h => exact ⟨u, v, h, hc⟩
    | inr h => exact ⟨v, u, h, hc.symm⟩

/-! ## Classifiers under the endpoint swap -/

/-- With trivial action on the Boolean output, invariance under exchanging
the two inputs forces the classifier to agree at both inputs. For an output
that also swaps, the identity is equivariant and separates the inputs
(`OmegaCodex.PrimitiveDifference.nontrivial_output_action`). -/
theorem symmetric_no_invariant_classifier :
    ∀ f : Bool → Bool, (∀ x, f (Bool.not x) = f x) → f false = f true := by
  intro f h
  have := h false
  simpa using this.symm

/-- Compatibility alias for `symmetric_no_invariant_classifier` (tests
invariance, not equivariance). -/
abbrev symmetric_no_equivariant_classifier := symmetric_no_invariant_classifier

/-- The swap really is an automorphism of the symmetric structure. -/
theorem swap_is_S2_automorphism :
    ∀ x y, S2 x y ↔ S2 (Bool.not x) (Bool.not y) := by decide

/-- Every endomap preserving the oriented edge fixes both endpoints. -/
theorem oriented_rigid_of_preserves (f : Bool → Bool)
    (preserves : ∀ x y, D2 x y → D2 (f x) (f y)) : ∀ x, f x = x := by
  have h := preserves false true (by decide)
  intro x
  cases x with
  | false => exact h.1
  | true => exact h.2

/-- The oriented two-element difference is rigid: any endomap preserving
and reflecting the oriented edge fixes both endpoints (delegates to
`oriented_rigid_of_preserves`). -/
theorem oriented_rigid (f : Bool → Bool)
    (hiff : ∀ x y, D2 x y ↔ D2 (f x) (f y)) : ∀ x, f x = x :=
  oriented_rigid_of_preserves f (fun x y h => (hiff x y).mp h)

/-- The oriented structure carries a separating classifier compatible with
the oriented edge in both directions. The identity supplies the example. -/
theorem oriented_classifier_exists :
    ∃ f : Bool → Bool,
      (∀ x y, D2 x y ↔ D2 (f x) (f y)) ∧ f false ≠ f true :=
  ⟨id, fun _ _ => Iff.rfl, by decide⟩

/-! ## The two-element transposition

The unique non-identity permutation of the two-element carrier is
`Bool.not`.  It is an automorphism of the symmetric object, carries
each orientation onto the other, and is the identity after two
applications.  Collision and symmetrization identify the two
orientations; the transposition is what they forget. -/

/-- One application of `Bool.not` carries the oriented edge onto its
reverse. -/
theorem swap_carries_D2_to_D2rev :
    ∀ x y, D2 x y ↔ D2rev (Bool.not x) (Bool.not y) := by decide

/-- Two applications restore the original oriented edge. -/
theorem swap_twice_restores_D2 :
    ∀ x y, D2 (Bool.not (Bool.not x)) (Bool.not (Bool.not y)) ↔ D2 x y := by
  intro x y
  simp [Bool.not_not]

/-- Two applications restore the reverse orientation as well. -/
theorem swap_twice_restores_D2rev :
    ∀ x y,
      D2rev (Bool.not (Bool.not x)) (Bool.not (Bool.not y)) ↔ D2rev x y := by
  intro x y
  simp [Bool.not_not]

/-- `S2` is definitionally the symmetrization of `D2`. -/
theorem sym_D2_eq_S2 : S2 = Sym D2 := rfl

/-- Pointwise `↔` version of `sym_D2rev_eq_S2` (avoids `funext` and `propext`). -/
theorem sym_D2rev_iff_S2 : ∀ x y, Sym D2rev x y ↔ S2 x y := by
  intro x y
  cases x <;> cases y <;> simp [Sym, D2rev, S2, D2, Aleph.Relation.directed]

/-- The reverse orientation has the same symmetrization (uses `funext`/`propext`). -/
theorem sym_D2rev_eq_S2 : Sym D2rev = S2 := by
  funext x y
  exact propext (sym_D2rev_iff_S2 x y)

/-- The same involution is an automorphism of `S2` and not of `D2`. -/
theorem swap_auto_of_S2_not_of_D2 :
    (∀ x y, S2 x y ↔ S2 (Bool.not x) (Bool.not y)) ∧
      ¬ (∀ x y, D2 x y ↔ D2 (Bool.not x) (Bool.not y)) := by
  constructor
  · exact swap_is_S2_automorphism
  · intro h
    have hx := (h false true).mp (by decide)
    exact absurd hx (by decide)

/-- Pointwise `↔` unpointed census (avoids `funext` and `propext`). -/
theorem bool_irrefl_nonempty_classification_iff (r : Bool → Bool → Prop)
    [inst : ∀ x y, Decidable (r x y)] (hi : Irrefl r)
    (hne : ∃ x y, r x y) :
    (∀ x y, r x y ↔ D2 x y) ∨ (∀ x y, r x y ↔ D2rev x y) ∨ (∀ x y, r x y ↔ S2 x y) := by
  by_cases hft : r false true
  · by_cases htf : r true false
    · right; right
      intro x y
      cases x <;> cases y
      · exact ⟨fun h => absurd h (hi false), fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => Or.inl (by decide), fun _ => hft⟩
      · exact ⟨fun _ => Or.inr (by decide), fun _ => htf⟩
      · exact ⟨fun h => absurd h (hi true), fun h => absurd h (by decide)⟩
    · left
      intro x y
      cases x <;> cases y
      · exact ⟨fun h => absurd h (hi false), fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => by decide, fun _ => hft⟩
      · exact ⟨fun h => absurd h htf, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (hi true), fun h => absurd h (by decide)⟩
  · have htf : r true false := by
      obtain ⟨x, y, hr⟩ := hne
      cases x <;> cases y
      · exact absurd hr (hi false)
      · exact absurd hr hft
      · exact hr
      · exact absurd hr (hi true)
    right; left
    intro x y
    cases x <;> cases y
    · exact ⟨fun h => absurd h (hi false), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h hft, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => by decide, fun _ => htf⟩
    · exact ⟨fun h => absurd h (hi true), fun h => absurd h (by decide)⟩

/-- Unpointed census: every inhabited irreflexive relation on the
two-element carrier is `D2`, `D2rev`, or `S2`. (Uses `funext` and `propext`;
see `bool_irrefl_nonempty_classification_iff` for the axiom-free form.) -/
theorem bool_irrefl_nonempty_classification (r : Bool → Bool → Prop)
    [inst : ∀ x y, Decidable (r x y)] (hi : Irrefl r)
    (hne : ∃ x y, r x y) : r = D2 ∨ r = D2rev ∨ r = S2 := by
  rcases bool_irrefl_nonempty_classification_iff r hi hne with h | h | h
  · left; funext x y; exact propext (h x y)
  · right; left; funext x y; exact propext (h x y)
  · right; right; funext x y; exact propext (h x y)

/-! ## A2: witnessed non-identification and multiplicity -/

/-- A single witness for a single orientation is consistent: neither a
reverse witness nor a second same-orientation witness is forced. -/
theorem single_oriented_witness_consistent :
    ∃ W : Bool → Bool → Nat,
      W false true = 1 ∧ W true false = 0 :=
  ⟨fun x y => if x = false ∧ y = true then 1 else 0, by decide, by decide⟩

/-- Witness multiplicity is data invisible to the induced assertion: two
witness assignments with different multiplicities induce the same
presence relation.  A2 refines A1 with data, not with new distinctions. -/
theorem multiplicity_invisible_to_presence :
    ∃ W1 W2 : Bool → Bool → Nat,
      W1 ≠ W2 ∧ ∀ x y, (0 < W1 x y ↔ 0 < W2 x y) := by
  refine ⟨fun _ _ => 1, fun _ _ => 2, ?_, by decide⟩
  intro h
  have := congrFun (congrFun h false) false
  omega

/-! ## Repetition: occurrences, not identity -/

/-- Asserting an already-present pair again adds nothing at the
membership level. -/
theorem repetition_no_new_content {p : Nat × Nat}
    (L : List (Nat × Nat)) (h : p ∈ L) :
    ∀ q, q ∈ L ++ [p] ↔ q ∈ L := by
  intro q
  constructor
  · intro hq
    cases List.mem_append.mp hq with
    | inl hq => exact hq
    | inr hq =>
        have : q = p := by
          cases hq with
          | head => rfl
          | tail _ h => cases h
        exact this ▸ h
  · intro hq
    exact List.mem_append.mpr (Or.inl hq)

/-- Yet repetition is a genuinely new occurrence: the occurrence count
grows.  Repetition creates another occurrence, never an identity. -/
theorem repetition_new_occurrence (L : List (Nat × Nat))
    (p : Nat × Nat) : (L ++ [p]).length = L.length + 1 := by
  simp

/-! ## Faithfulness is a demand, not a fact -/

/-- Constant presentations into any irreflexive target lose every
asserted pair: unfaithful presentations exist, so preservation of a
distinction is an external demand on presentations.
Boundary: the formal statement is only `¬ r' v v` for a supplied point
`v`; no constant presentation or source witness is packaged here. -/
theorem const_presentation_unfaithful {β : Type} {r' : β → β → Prop}
    (hi : Irrefl r') (v : β) : ¬ r' v v := hi v

/-- The identity presentation is faithful. -/
theorem id_presentation_faithful {α : Type} {r : α → α → Prop}
    {a b : α} (h : r a b) : r (id a) (id b) := h

/-! ## A4: irreducibility under an admitted operation family -/

/-- Closure of an operation family under identity and composition. -/
inductive Clos {α : Type} (F : (α → α) → Prop) : (α → α) → Prop where
  | base {f : α → α} : F f → Clos F f
  | id : Clos F id
  | comp {f g : α → α} : Clos F f → Clos F g → Clos F (f ∘ g)

/-- Irreducibility of a pair under an admitted family: no admitted
composite identifies the pair. -/
def Irred {α : Type} (F : (α → α) → Prop) (a b : α) : Prop :=
  ∀ f, Clos F f → f a ≠ f b

/-- The closure of the empty family is extensionally the identity. -/
theorem clos_empty_id {α : Type} :
    ∀ f, Clos (fun _ : α → α => False) f → ∀ x, f x = x := by
  intro f hf
  induction hf with
  | base h => exact h.elim
  | id => intro _; rfl
  | comp _ _ ihf ihg =>
      intro x
      show _ = x
      rw [Function.comp_apply, ihg, ihf]

/-- A4 over the empty family is exactly A3: with no admitted operations,
irreducibility is metatheoretic inequality. -/
theorem irred_empty_iff_ne {α : Type} (a b : α) :
    Irred (fun _ : α → α => False) a b ↔ a ≠ b := by
  constructor
  · intro h
    exact h id Clos.id
  · intro hne f hf he
    have ha := clos_empty_id f hf a
    have hb := clos_empty_id f hf b
    exact hne ((ha.symm.trans he).trans hb)

/-- Irreducibility is antitone in the admitted family: admitting more
operations can only erase differences. -/
theorem irred_antitone {α : Type} {F G : (α → α) → Prop}
    (hsub : ∀ f, F f → G f) {a b : α} (h : Irred G a b) :
    Irred F a b := by
  intro f hf
  refine h f ?_
  induction hf with
  | base hb => exact Clos.base (hsub _ hb)
  | id => exact Clos.id
  | comp _ _ ihf ihg => exact Clos.comp ihf ihg

/-- One admitted merger erases every difference it touches: A3 does not
imply A4 for nonempty families.  Relative to the full function family no
pair is irreducible — difference under A4 is family-relative all the way
down. -/
theorem merger_erases {α : Type} {F : (α → α) → Prop} {v : α}
    (hF : F (fun _ => v)) (a b : α) : ¬ Irred F a b :=
  fun h => h _ (Clos.base hF) rfl

#print axioms irrefl_witness_ne
#print axioms D2_initial_pointed
#print axioms bool_irrefl_witness_classification_iff
#print axioms bool_irrefl_witness_classification
#print axioms bool_irrefl_nonempty_classification_iff
#print axioms bool_irrefl_nonempty_classification
#print axioms sym_D2rev_iff_S2
#print axioms sym_D2rev_eq_S2
#print axioms symmetric_no_invariant_classifier
#print axioms oriented_rigid_of_preserves
#print axioms oriented_rigid
#print axioms irred_empty_iff_ne
#print axioms merger_erases

end PrimDiff

/-! ## Public theorem axiom census -/

#print axioms PrimDiff.D2_S2_collapse_equiv
#print axioms PrimDiff.D2_initial_pointed
#print axioms PrimDiff.D2_irrefl
#print axioms PrimDiff.D2_not_pointed_iso_S2
#print axioms PrimDiff.D2_witness
#print axioms PrimDiff.S2_irrefl
#print axioms PrimDiff.bare_collapse_admissible
#print axioms PrimDiff.bool_irrefl_nonempty_classification
#print axioms PrimDiff.bool_irrefl_witness_classification
#print axioms PrimDiff.clos_empty_id
#print axioms PrimDiff.collapse_unobstructed_without_fidelity
#print axioms PrimDiff.collision_not_irrefl
#print axioms PrimDiff.collision_of_identifying_witness
#print axioms PrimDiff.collision_transpose_invariant
#print axioms PrimDiff.const_presentation_unfaithful
#print axioms PrimDiff.factors_through_point_iff
#print axioms PrimDiff.id_presentation_faithful
#print axioms PrimDiff.irred_antitone
#print axioms PrimDiff.irred_empty_iff_ne
#print axioms PrimDiff.irrefl_witness_ne
#print axioms PrimDiff.merger_erases
#print axioms PrimDiff.meta_diff_without_assertion
#print axioms PrimDiff.multiplicity_invisible_to_presence
#print axioms PrimDiff.no_witness_on_subsingleton
#print axioms PrimDiff.obstruction_under_irrefl
#print axioms PrimDiff.one_point_hosts_bare_witness
#print axioms PrimDiff.orientation_data_invisible_to_collapse
#print axioms PrimDiff.oriented_classifier_exists
#print axioms PrimDiff.oriented_rigid
#print axioms PrimDiff.push_witness
#print axioms PrimDiff.repetition_new_occurrence
#print axioms PrimDiff.repetition_no_new_content
#print axioms PrimDiff.selfdiff_consistent
#print axioms PrimDiff.single_oriented_witness_consistent
#print axioms PrimDiff.swap_auto_of_S2_not_of_D2
#print axioms PrimDiff.swap_carries_D2_to_D2rev
#print axioms PrimDiff.swap_is_S2_automorphism
#print axioms PrimDiff.swap_twice_restores_D2
#print axioms PrimDiff.swap_twice_restores_D2rev
#print axioms PrimDiff.sym_D2_eq_S2
#print axioms PrimDiff.sym_D2rev_eq_S2
#print axioms PrimDiff.symm_selfdiff_consistent
#print axioms PrimDiff.symmetric_no_invariant_classifier
#print axioms PrimDiff.witnessed_irrefl_on_every_larger_carrier
