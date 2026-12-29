import Aleph.«0.0.2.0.0.PointedInitiality»

/-!
# Morphism classes and initiality of two-element candidates

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file
`research/s9_obligations/lean/S9Obligations/MorphismClasses.lean` (claim registry unit
L57-research-18, five entries with verdict INTEGRATE_LEAN). This module is a Lean 4.33
core-only reconstruction. The source imports a legacy library and cites its
`D2_initial_pointed` and `Transpose`; here the two cited cells are proved directly and the
candidates `D2`, `S2` and the predicate `Irrefl` are those of PointedInitiality (DER-102).
Statements and most proofs follow the source closely. The docstrings are rewritten, and the
references of the source to its bounded finite table are not carried.

Layer: formal distinction. A menu of five conditions on maps, two classes of objects, and
for each of the 32 classes of maps the question whether some two-element candidate has
exactly one map of that class into every object. Nothing here is a structural obstruction
in the sense of a located repair, an operational specification or a performed witnessing.

The declared setting (supplied, not derived).
* Candidates: pointed relations on `Bool` with an asserted pair, `(Bool, r0, a0, b0)` with
  `r0 a0 b0`.
* Objects, primary class: every carrier `α : Type` with a relation `r`, two points `a b`
  and `r a b`. Irreflexivity is not imposed and `a = b` is allowed. Secondary class: the
  same with `Irrefl r`.
* The menu, for `f : Bool → α`: P (points preserved), E (edges preserved), NE (non-edges
  preserved, in the form `¬ r0 x y → ¬ r (f x) (f y)`), I (injective), S (surjective).
* Initial for a class `C`: exactly one map satisfying the conditions of `C` into every
  object, where "exactly one" is existence plus pointwise equality of any other.

Content.
* Positive cells on every carrier: `two_element_pointed_map_unique` (`{P}`),
  `D2_initial_P_E`, `FULL2_initial_P_NE`, and over irreflexive objects
  `two_element_initial_P_I_irrefl`, `D2_initial_P_E_I_irrefl`, `S2_initial_P_NE_irrefl`,
  `S2_initial_P_NE_I_irrefl`, with `pointed_map_injective_of_irrefl`.
* Negative cells, one countermodel object each: `no_injection_into_point`,
  `no_surjection_onto_three`, `two_copies_not_unique`,
  `diagonal_candidate_not_pointed_into_D2`, `extra_edge_not_into_D2`,
  `non_edge_not_into_point`, `S2_not_P_E_into_D2`, `D2_not_P_NE_into_S2`,
  `no_surjection_onto_three_irrefl`, `two_irrefl_copies_not_unique`.
* Per class: `initial_P_iff`, `initial_P_E_iff`, `initial_P_NE_iff` (decidable candidate),
  `not_initial_P_E_NE`.
* Over all 32 classes: `admits_primary_iff` and `admits_primary_exactly` (exactly `{P}`,
  `{P,E}`, `{P,NE}`), `admits_secondary_iff` and `admits_secondary_exactly` (those three
  and the same with I added).

Overlap with DER-102, stated and not hidden. `D2_initial_P_E` is `d2_initial` of
PointedInitiality in the unbundled form of the menu, and `S2_not_P_E_into_D2` is its
`s2_no_hom_to_d2`. They are restated because the classification quantifies over classes as
data (`MClass.Cond`) and needs the cells in that form. New relative to DER-102: the
conditions NE, I and S, the secondary object class, the per-class characterisations and
the two classification statements. The overlap is tied down by `d2_initial_iff_P_E_cell`
and `s2_no_hom_iff_P_E_cell` at the end of the module.

Scope of every statement: the declared menu of five conditions, the declared two object
classes, and candidates on `Bool`. No claim is made about other conditions on maps, other
object classes, or candidates on other carriers. In particular "exactly these classes" is
exhaustive over the 32 classes of this menu and says nothing outside it. No cost measure
occurs and no minimum is claimed. `initial_P_NE_iff` assumes a decidable candidate
relation; its right-to-left direction and `not_initial_P_E_NE` do not.

Not carried: the bounded table of the source (objects of carrier at most 4), which is a
finite computation there and is replaced here by an independent enumeration in
`scripts/check_morphism_classes.py` at a smaller bound.
-/

namespace WitnessedDifference.MorphismClasses

open Aleph.PointedRelations (D2 S2 Irrefl)

/-! ## The menu, as predicates on a map out of a two-element candidate -/

/-- P: the designated points are preserved, `f a0 = a` and `f b0 = b`. -/
abbrev PreservesPoints {α : Type} (f : Bool → α) (a0 b0 : Bool) (a b : α) : Prop :=
  f a0 = a ∧ f b0 = b

/-- E: edges are preserved, `r0 x y → r (f x) (f y)`. -/
abbrev PreservesEdges {α : Type} (r0 : Bool → Bool → Prop) (r : α → α → Prop)
    (f : Bool → α) : Prop :=
  ∀ x y, r0 x y → r (f x) (f y)

/-- NE: non-edges are preserved, `¬ r0 x y → ¬ r (f x) (f y)`, kept in this form. It is the
same as its contrapositive only over decidable relations. -/
abbrev PreservesNonEdges {α : Type} (r0 : Bool → Bool → Prop) (r : α → α → Prop)
    (f : Bool → α) : Prop :=
  ∀ x y, ¬ r0 x y → ¬ r (f x) (f y)

/-- I: injective, `f x = f y → x = y`. -/
abbrev Injective {α : Type} (f : Bool → α) : Prop :=
  ∀ x y, f x = f y → x = y

/-- S: surjective, every point of the target carrier is hit. -/
abbrev Surjective {α : Type} (f : Bool → α) : Prop :=
  ∀ z : α, ∃ x, f x = z

/-! ## Countermodel objects -/

/-- The full relation on a carrier. On `Unit` it is the one-point object with a loop. -/
def Full (α : Type) : α → α → Prop := fun _ _ => True

/-- The full relation on `Bool`. -/
def FULL2 : Bool → Bool → Prop := fun _ _ => True

/-- Two disjoint copies of a candidate on `Bool × Bool`: a pair is related exactly when both
points lie in the same copy and the candidate relates their first components. -/
def Doubled (r0 : Bool → Bool → Prop) : Bool × Bool → Bool × Bool → Prop :=
  fun p q => p.2 = q.2 ∧ r0 p.1 q.1

/-- The single edge `(0, 1)` on `Fin 3`. -/
def ThreeChain : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1

/-- Two flags of one `Bool` cannot both hold. -/
theorem not_both {b : Bool} (h1 : b = false) (h2 : b = true) : False :=
  Bool.noConfusion (h1.symm.trans h2)

/-- A map out of `Bool` that separates the two points is injective. -/
theorem injective_of_ne {α : Type} (f : Bool → α) (h : f false ≠ f true) :
    Injective f := by
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

/-! ## Facts about the two candidates of PointedInitiality used below -/

/-- The asserted edge of `D2`. -/
theorem D2_witness : D2 false true := ⟨rfl, rfl⟩

/-- `D2` has no loop. -/
theorem D2_irrefl : Irrefl D2 := fun _ h => Bool.noConfusion (h.1.symm.trans h.2)

/-- `S2` has no loop. -/
theorem S2_irrefl : Irrefl S2 := fun _ h =>
  h.elim (fun k => Bool.noConfusion (k.1.symm.trans k.2))
    (fun k => Bool.noConfusion (k.2.symm.trans k.1))

/-- An asserted pair of an irreflexive relation has distinct endpoints. -/
theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) : a ≠ b :=
  fun he => hi b (he ▸ h)

/-! ## Positive cells of the primary object class -/

/-- Class `{P}`: from a candidate pointed at two distinct points there is exactly one
point-preserving map to every pair of points of every carrier. Neither relation occurs,
and the asserted pair of the object is not used (the source carries it as a hypothesis). -/
theorem two_element_pointed_map_unique {α : Type} (a b : α) (a0 b0 : Bool) (hne : a0 ≠ b0) :
    ∃ f : Bool → α, PreservesPoints f a0 b0 a b ∧
      ∀ g : Bool → α, PreservesPoints g a0 b0 a b → ∀ t, g t = f t := by
  cases a0 with
  | false =>
    cases b0 with
    | false => exact absurd rfl hne
    | true =>
      refine ⟨fun t => cond t b a, ⟨rfl, rfl⟩, fun g hg t => ?_⟩
      cases t with
      | false => exact hg.1
      | true => exact hg.2
  | true =>
    cases b0 with
    | false =>
      refine ⟨fun t => cond t a b, ⟨rfl, rfl⟩, fun g hg t => ?_⟩
      cases t with
      | false => exact hg.2
      | true => exact hg.1
    | true => exact absurd rfl hne

/-- Class `{P,E}`, candidate `D2`: exactly one point- and edge-preserving map into every
object with an asserted pair. In the bundled form this is `d2_initial` of PointedInitiality
(DER-102); it is restated here in the menu's form because the classification uses it. -/
theorem D2_initial_P_E {α : Type} (r : α → α → Prop) (a b : α) (h : r a b) :
    ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesEdges D2 r f) ∧
      ∀ g : Bool → α, (PreservesPoints g false true a b ∧ PreservesEdges D2 r g) →
        ∀ t, g t = f t := by
  obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b false true (by decide)
  refine ⟨f, ⟨hf, ?_⟩, fun g ⟨hg, _⟩ => hu g hg⟩
  intro x y hxy
  rw [hxy.1, hxy.2, hf.1, hf.2]
  exact h

/-- Class `{P,NE}`, candidate `FULL2`: the full candidate has no non-edge, so NE is vacuous
and the point-preserving map is the only one. The asserted pair of the object is not used. -/
theorem FULL2_initial_P_NE {α : Type} (r : α → α → Prop) (a b : α) :
    ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesNonEdges FULL2 r f) ∧
      ∀ g : Bool → α, (PreservesPoints g false true a b ∧ PreservesNonEdges FULL2 r g) →
        ∀ t, g t = f t := by
  obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b false true (by decide)
  refine ⟨f, ⟨hf, ?_⟩, fun g ⟨hg, _⟩ => hu g hg⟩
  intro x y hn
  exact absurd trivial hn

/-! ## Negative cells of the primary object class: one countermodel object each -/

/-- The one-point object with a loop has an asserted pair, and no map from `Bool` into a
point is injective. So no class containing I has a morphism into it. -/
theorem no_injection_into_point :
    Full Unit () () ∧ ∀ f : Bool → Unit, ¬ Injective f :=
  ⟨trivial, fun _ hi => Bool.noConfusion (hi false true rfl)⟩

/-- The full relation on three points has an asserted pair, and no map from `Bool` is onto
three points. So no class containing S has a morphism into it. -/
theorem no_surjection_onto_three :
    Full (Fin 3) 0 0 ∧ ∀ f : Bool → Fin 3, ¬ Surjective f := by
  refine ⟨trivial, fun f hs => ?_⟩
  have key : ∀ u v : Fin 3, ∃ z : Fin 3, z ≠ u ∧ z ≠ v := by decide
  obtain ⟨z, hzu, hzv⟩ := key (f false) (f true)
  obtain ⟨x, hx⟩ := hs z
  cases x with
  | false => exact hzu hx.symm
  | true => exact hzv hx.symm

/-- The doubled candidate has an asserted pair, and the two copy inclusions are different
maps that both preserve edges and non-edges. So uniqueness fails for every class without
P, I and S, for every candidate. -/
theorem two_copies_not_unique (r0 : Bool → Bool → Prop) (a0 b0 : Bool) (h : r0 a0 b0) :
    Doubled r0 (a0, false) (b0, false) ∧
    ∃ f1 f2 : Bool → Bool × Bool,
      (∃ t, f1 t ≠ f2 t) ∧
      PreservesEdges r0 (Doubled r0) f1 ∧ PreservesEdges r0 (Doubled r0) f2 ∧
      PreservesNonEdges r0 (Doubled r0) f1 ∧ PreservesNonEdges r0 (Doubled r0) f2 := by
  refine ⟨⟨rfl, h⟩, fun x => (x, false), fun x => (x, true), ⟨false, by decide⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ⟨rfl, hxy⟩
  · intro x y hxy
    exact ⟨rfl, hxy⟩
  · intro x y hn hd
    exact hn hd.2
  · intro x y hn hd
    exact hn hd.2

/-- A candidate pointed twice at one point has no point-preserving map into `D2`. -/
theorem diagonal_candidate_not_pointed_into_D2 (o : Bool) (f : Bool → Bool) :
    ¬ PreservesPoints f o o false true :=
  fun ⟨h1, h2⟩ => Bool.noConfusion (h1.symm.trans h2)

/-- A candidate pointed at two distinct points that asserts any pair other than its
designated one has no point- and edge-preserving map into `D2`. -/
theorem extra_edge_not_into_D2 (r0 : Bool → Bool → Prop) (a0 b0 : Bool) (hne : a0 ≠ b0)
    (hextra : ∃ x y, (x, y) ≠ (a0, b0) ∧ r0 x y) (f : Bool → Bool)
    (hp : PreservesPoints f a0 b0 false true) : ¬ PreservesEdges r0 D2 f := by
  intro he
  obtain ⟨x, y, hxy, hr⟩ := hextra
  have hd : D2 (f x) (f y) := he x y hr
  obtain ⟨hfa, hfb⟩ := hp
  cases a0 <;> cases b0 <;> cases x <;> cases y <;> simp_all [D2]

/-- A candidate with a non-edge has no non-edge-preserving map into the one-point object
with a loop: the only map sends the non-edge onto the loop. -/
theorem non_edge_not_into_point (r0 : Bool → Bool → Prop) (hn : ∃ x y, ¬ r0 x y)
    (f : Bool → Unit) : ¬ PreservesNonEdges r0 (Full Unit) f := by
  intro hne
  obtain ⟨x, y, hxy⟩ := hn
  exact hne x y hxy trivial

/-! ## The secondary object class (irreflexivity imposed) -/

/-- Over an irreflexive object the point-preserving map out of a candidate pointed at two
distinct points is injective. So adding I to a class containing P changes nothing over
irreflexive objects. -/
theorem pointed_map_injective_of_irrefl {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) (a0 b0 : Bool) (hne : a0 ≠ b0) (f : Bool → α)
    (hp : PreservesPoints f a0 b0 a b) : Injective f := by
  have hab : a ≠ b := irrefl_witness_ne hi h
  cases a0 with
  | false =>
    cases b0 with
    | false => exact absurd rfl hne
    | true =>
      apply injective_of_ne
      rw [hp.1, hp.2]
      exact hab
  | true =>
    cases b0 with
    | false =>
      apply injective_of_ne
      rw [hp.1, hp.2]
      exact fun e => hab e.symm
    | true => exact absurd rfl hne

/-- Class `{P,I}` over irreflexive objects: any candidate pointed at two distinct points
has exactly one morphism into every object. -/
theorem two_element_initial_P_I_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)
    (a b : α) (h : r a b) (a0 b0 : Bool) (hne : a0 ≠ b0) :
    ∃ f : Bool → α, (PreservesPoints f a0 b0 a b ∧ Injective f) ∧
      ∀ g : Bool → α, (PreservesPoints g a0 b0 a b ∧ Injective g) → ∀ t, g t = f t := by
  obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b a0 b0 hne
  exact ⟨f, ⟨hf, pointed_map_injective_of_irrefl hi h a0 b0 hne f hf⟩,
    fun g ⟨hg, _⟩ => hu g hg⟩

/-- Class `{P,E,I}` over irreflexive objects, candidate `D2`. -/
theorem D2_initial_P_E_I_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)
    (a b : α) (h : r a b) :
    ∃ f : Bool → α,
      (PreservesPoints f false true a b ∧ PreservesEdges D2 r f ∧ Injective f) ∧
      ∀ g : Bool → α,
        (PreservesPoints g false true a b ∧ PreservesEdges D2 r g ∧ Injective g) →
        ∀ t, g t = f t := by
  obtain ⟨f, ⟨hfp, hfe⟩, hu⟩ := D2_initial_P_E r a b h
  exact ⟨f, ⟨hfp, hfe, pointed_map_injective_of_irrefl hi h false true (by decide) f hfp⟩,
    fun g ⟨hgp, hge, _⟩ => hu g ⟨hgp, hge⟩⟩

/-- Class `{P,NE}` over irreflexive objects, candidate `S2`: the non-edges of `S2` are the
two loops, and irreflexivity of the object supplies `¬ r a a` and `¬ r b b`. The asserted
pair of the object is not used. -/
theorem S2_initial_P_NE_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)
    (a b : α) :
    ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesNonEdges S2 r f) ∧
      ∀ g : Bool → α, (PreservesPoints g false true a b ∧ PreservesNonEdges S2 r g) →
        ∀ t, g t = f t := by
  obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b false true (by decide)
  refine ⟨f, ⟨hf, ?_⟩, fun g ⟨hg, _⟩ => hu g hg⟩
  obtain ⟨hfa, hfb⟩ := hf
  intro x y hn
  cases x <;> cases y
  · rw [hfa]
    exact hi a
  · exact absurd (Or.inl ⟨rfl, rfl⟩ : S2 false true) hn
  · exact absurd (Or.inr ⟨rfl, rfl⟩ : S2 true false) hn
  · rw [hfb]
    exact hi b

/-- Class `{P,NE,I}` over irreflexive objects, candidate `S2`. -/
theorem S2_initial_P_NE_I_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)
    (a b : α) (h : r a b) :
    ∃ f : Bool → α,
      (PreservesPoints f false true a b ∧ PreservesNonEdges S2 r f ∧ Injective f) ∧
      ∀ g : Bool → α,
        (PreservesPoints g false true a b ∧ PreservesNonEdges S2 r g ∧ Injective g) →
        ∀ t, g t = f t := by
  obtain ⟨f, ⟨hfp, hfn⟩, hu⟩ := S2_initial_P_NE_irrefl r hi a b
  exact ⟨f, ⟨hfp, hfn, pointed_map_injective_of_irrefl hi h false true (by decide) f hfp⟩,
    fun g ⟨hgp, hgn, _⟩ => hu g ⟨hgp, hgn⟩⟩

/-- No point- and edge-preserving map from `S2` into `D2`: the reverse edge of `S2` would
land on a non-edge of `D2`. -/
theorem S2_not_P_E_into_D2 (f : Bool → Bool) (hp : PreservesPoints f false true false true) :
    ¬ PreservesEdges S2 D2 f := by
  intro he
  have h1 : D2 (f true) (f false) := he true false (Or.inr ⟨rfl, rfl⟩)
  rw [hp.2, hp.1] at h1
  exact Bool.noConfusion h1.1

/-- No point- and non-edge-preserving map from `D2` into `S2`: the non-edge `(true, false)`
of `D2` would land on an edge of `S2`. -/
theorem D2_not_P_NE_into_S2 (f : Bool → Bool) (hp : PreservesPoints f false true false true) :
    ¬ PreservesNonEdges D2 S2 f := by
  intro hne
  have h1 : ¬ S2 (f true) (f false) := hne true false (fun h => Bool.noConfusion h.1)
  rw [hp.2, hp.1] at h1
  exact h1 (Or.inr ⟨rfl, rfl⟩)

/-- The single-edge object on three points is irreflexive, asserts its pair, and has no
surjection from `Bool`. -/
theorem no_surjection_onto_three_irrefl :
    Irrefl ThreeChain ∧ ThreeChain 0 1 ∧ ∀ f : Bool → Fin 3, ¬ Surjective f := by
  refine ⟨?_, ⟨rfl, rfl⟩, no_surjection_onto_three.2⟩
  intro x hx
  obtain ⟨h0, h1⟩ := hx
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The doubled candidate of an irreflexive candidate is irreflexive, and the two copy
inclusions are different, preserve edges and non-edges, and are injective. So uniqueness
fails over irreflexive objects for every class without P and S. -/
theorem two_irrefl_copies_not_unique (r0 : Bool → Bool → Prop) (hi : Irrefl r0)
    (a0 b0 : Bool) (h : r0 a0 b0) :
    Irrefl (Doubled r0) ∧ Doubled r0 (a0, false) (b0, false) ∧
    ∃ f1 f2 : Bool → Bool × Bool,
      (∃ t, f1 t ≠ f2 t) ∧
      PreservesEdges r0 (Doubled r0) f1 ∧ PreservesEdges r0 (Doubled r0) f2 ∧
      PreservesNonEdges r0 (Doubled r0) f1 ∧ PreservesNonEdges r0 (Doubled r0) f2 ∧
      Injective f1 ∧ Injective f2 := by
  refine ⟨fun p hp => hi p.1 hp.2, ⟨rfl, h⟩, fun x => (x, false), fun x => (x, true),
    ⟨false, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact ⟨rfl, hxy⟩
  · intro x y hxy
    exact ⟨rfl, hxy⟩
  · intro x y hn hd
    exact hn hd.2
  · intro x y hn hd
    exact hn hd.2
  · intro x y hxy
    exact congrArg Prod.fst hxy
  · intro x y hxy
    exact congrArg Prod.fst hxy

/-! ## Classes as data, and what each class admits -/

/-- A morphism class: one flag per menu condition, in menu order. There are 32 values. -/
structure MClass where
  P : Bool
  E : Bool
  NE : Bool
  I : Bool
  S : Bool
  deriving DecidableEq

/-- The class `{P}`. -/
def classP : MClass := ⟨true, false, false, false, false⟩

/-- The class `{P,E}`. -/
def classPE : MClass := ⟨true, true, false, false, false⟩

/-- The class `{P,NE}`. -/
def classPNE : MClass := ⟨true, false, true, false, false⟩

/-- The class `{P,E,NE}`. -/
def classPENE : MClass := ⟨true, true, true, false, false⟩

/-- The class `{P,I}`. -/
def classPI : MClass := ⟨true, false, false, true, false⟩

/-- The class `{P,E,I}`. -/
def classPEI : MClass := ⟨true, true, false, true, false⟩

/-- The class `{P,NE,I}`. -/
def classPNEI : MClass := ⟨true, false, true, true, false⟩

/-- A `C`-morphism from the candidate `(Bool, r0, a0, b0)` to the object `(α, r, a, b)`:
every condition in `C` holds of `f`, each in the menu's own form. -/
def MClass.Cond (C : MClass) {α : Type} (r0 : Bool → Bool → Prop) (a0 b0 : Bool)
    (r : α → α → Prop) (a b : α) (f : Bool → α) : Prop :=
  (C.P = true → PreservesPoints f a0 b0 a b) ∧
  (C.E = true → PreservesEdges r0 r f) ∧
  (C.NE = true → PreservesNonEdges r0 r f) ∧
  (C.I = true → Injective f) ∧
  (C.S = true → Surjective f)

/-- `(Bool, r0, a0, b0)` is initial for `C` over the primary object class: every pointed
structure with an asserted pair, on every carrier, has exactly one `C`-morphism from it. -/
def MClass.InitialPrimary (C : MClass) (r0 : Bool → Bool → Prop) (a0 b0 : Bool) : Prop :=
  ∀ (α : Type) (r : α → α → Prop) (a b : α), r a b →
    ∃ f : Bool → α, C.Cond r0 a0 b0 r a b f ∧
      ∀ g : Bool → α, C.Cond r0 a0 b0 r a b g → ∀ t, g t = f t

/-- The same over the secondary object class: irreflexive objects only. -/
def MClass.InitialSecondary (C : MClass) (r0 : Bool → Bool → Prop) (a0 b0 : Bool) : Prop :=
  ∀ (α : Type) (r : α → α → Prop), Irrefl r → ∀ (a b : α), r a b →
    ∃ f : Bool → α, C.Cond r0 a0 b0 r a b f ∧
      ∀ g : Bool → α, C.Cond r0 a0 b0 r a b g → ∀ t, g t = f t

/-- `C` leaves some two-element candidate initial over the primary object class. -/
def MClass.AdmitsPrimary (C : MClass) : Prop :=
  ∃ (r0 : Bool → Bool → Prop) (a0 b0 : Bool), r0 a0 b0 ∧ C.InitialPrimary r0 a0 b0

/-- `C` leaves some irreflexive two-element candidate initial over the secondary object
class. -/
def MClass.AdmitsSecondary (C : MClass) : Prop :=
  ∃ (r0 : Bool → Bool → Prop) (a0 b0 : Bool),
    Irrefl r0 ∧ r0 a0 b0 ∧ C.InitialSecondary r0 a0 b0

/-! ### Per-class verdicts over the primary object class, for the classes with P and without I, S -/

/-- Class `{P}`: a candidate is initial exactly when it is pointed at two distinct points. -/
theorem initial_P_iff (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    classP.InitialPrimary r0 a0 b0 ↔ a0 ≠ b0 := by
  constructor
  · intro hinit hab
    subst hab
    obtain ⟨f, hf, _⟩ := hinit Bool D2 false true D2_witness
    exact diagonal_candidate_not_pointed_into_D2 _ f (hf.1 rfl)
  · intro hne α r a b h
    obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b a0 b0 hne
    refine ⟨f, ⟨fun _ => hf, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
      fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩, ?_⟩
    intro g hg t
    exact hu g (hg.1 rfl) t

/-- Class `{P,E}`: a candidate is initial exactly when it is pointed at two distinct points
and asserts no pair beyond its designated one, that is, when it is `D2` up to the pointing. -/
theorem initial_P_E_iff (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    classPE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y → x = a0 ∧ y = b0) := by
  constructor
  · intro hinit
    obtain ⟨f, hf, _⟩ := hinit Bool D2 false true D2_witness
    have hp : PreservesPoints f a0 b0 false true := hf.1 rfl
    have he : PreservesEdges r0 D2 f := hf.2.1 rfl
    have hne : a0 ≠ b0 := fun hab => by
      subst hab
      exact diagonal_candidate_not_pointed_into_D2 _ f hp
    refine ⟨hne, fun x y hr => ?_⟩
    by_cases hxy : x = a0 ∧ y = b0
    · exact hxy
    · exfalso
      exact extra_edge_not_into_D2 r0 a0 b0 hne
        ⟨x, y, fun e => hxy ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, hr⟩ f hp he
  · intro ⟨hne, hsingle⟩ α r a b h
    obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b a0 b0 hne
    refine ⟨f, ⟨fun _ => hf, fun _ x y hr => ?_, fun e => Bool.noConfusion e,
      fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩, ?_⟩
    · obtain ⟨hx, hy⟩ := hsingle x y hr
      rw [hx, hy, hf.1, hf.2]
      exact h
    · intro g hg t
      exact hu g (hg.1 rfl) t

/-- Class `{P,NE}`: a decidable candidate is initial exactly when it is pointed at two
distinct points and asserts every pair. Decidability of the candidate's relation is what
turns "no non-edge" into "every pair". -/
theorem initial_P_NE_iff (r0 : Bool → Bool → Prop) [∀ x y, Decidable (r0 x y)]
    (a0 b0 : Bool) :
    classPNE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y) := by
  constructor
  · intro hinit
    obtain ⟨f, hf, _⟩ := hinit Bool D2 false true D2_witness
    have hp : PreservesPoints f a0 b0 false true := hf.1 rfl
    have hne : a0 ≠ b0 := fun hab => by
      subst hab
      exact diagonal_candidate_not_pointed_into_D2 _ f hp
    refine ⟨hne, fun x y => ?_⟩
    by_cases hr : r0 x y
    · exact hr
    · exfalso
      obtain ⟨fU, hfU, _⟩ := hinit Unit (Full Unit) () () trivial
      exact non_edge_not_into_point r0 ⟨x, y, hr⟩ fU (hfU.2.2.1 rfl)
  · intro ⟨hne, hfull⟩ α r a b h
    obtain ⟨f, hf, hu⟩ := two_element_pointed_map_unique a b a0 b0 hne
    refine ⟨f, ⟨fun _ => hf, fun e => Bool.noConfusion e, fun _ x y hn => absurd (hfull x y) hn,
      fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩, ?_⟩
    intro g hg t
    exact hu g (hg.1 rfl) t

/-- Class `{P,E,NE}`: no candidate is initial over the primary object class. The
edge-preserving map into `D2` refutes `r0 a0 a0`; the non-edge-preserving map into the
one-point object with a loop refutes its negation. No decidability is needed. -/
theorem not_initial_P_E_NE (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    ¬ classPENE.InitialPrimary r0 a0 b0 := by
  intro hinit
  obtain ⟨fD, hfD, _⟩ := hinit Bool D2 false true D2_witness
  obtain ⟨fU, hfU, _⟩ := hinit Unit (Full Unit) () () trivial
  have hp : PreservesPoints fD a0 b0 false true := hfD.1 rfl
  have he : PreservesEdges r0 D2 fD := hfD.2.1 rfl
  have hn : PreservesNonEdges r0 (Full Unit) fU := hfU.2.2.1 rfl
  have hloop : ¬ r0 a0 a0 := fun hr => by
    have hd : D2 (fD a0) (fD a0) := he a0 a0 hr
    rw [hp.1] at hd
    exact Bool.noConfusion hd.2
  exact hn a0 a0 hloop trivial

/-! ### Which classes leave some two-element object initial -/

/-- **Over the primary object class, on every carrier: a class leaves some two-element
candidate initial exactly when it contains P, contains neither I nor S, and does not
contain both E and NE.** -/
theorem admits_primary_iff (C : MClass) :
    C.AdmitsPrimary ↔ (C.P = true ∧ C.I = false ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true)) := by
  constructor
  · intro ⟨r0, a0, b0, h, hinit⟩
    have hI : C.I = false := by
      cases hi : C.I with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨f, hf, _⟩ := hinit Unit (Full Unit) () () trivial
        exact no_injection_into_point.2 f (hf.2.2.2.1 hi)
    have hS : C.S = false := by
      cases hs : C.S with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨f, hf, _⟩ := hinit (Fin 3) (Full (Fin 3)) 0 0 trivial
        exact no_surjection_onto_three.2 f (hf.2.2.2.2 hs)
    have hP : C.P = true := by
      cases hp : C.P with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨hobj, f1, f2, ⟨t, hne⟩, he1, he2, hn1, hn2⟩ := two_copies_not_unique r0 a0 b0 h
        obtain ⟨f, _, hu⟩ := hinit (Bool × Bool) (Doubled r0) (a0, false) (b0, false) hobj
        have c1 : C.Cond r0 a0 b0 (Doubled r0) (a0, false) (b0, false) f1 :=
          ⟨fun e => (not_both hp e).elim, fun _ => he1, fun _ => hn1,
           fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩
        have c2 : C.Cond r0 a0 b0 (Doubled r0) (a0, false) (b0, false) f2 :=
          ⟨fun e => (not_both hp e).elim, fun _ => he2, fun _ => hn2,
           fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩
        exact hne ((hu f1 c1 t).trans (hu f2 c2 t).symm)
    refine ⟨hP, hI, hS, fun ⟨hE, hNE⟩ => ?_⟩
    apply not_initial_P_E_NE r0 a0 b0
    intro α r a b hab
    obtain ⟨f, hf, hu⟩ := hinit α r a b hab
    refine ⟨f, ⟨fun _ => hf.1 hP, fun _ => hf.2.1 hE, fun _ => hf.2.2.1 hNE,
      fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩, ?_⟩
    intro g hg t
    exact hu g ⟨fun _ => hg.1 rfl, fun _ => hg.2.1 rfl, fun _ => hg.2.2.1 rfl,
      fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩ t
  · intro ⟨hP, hI, hS, hEN⟩
    cases hE : C.E with
    | true =>
      refine ⟨D2, false, true, D2_witness, ?_⟩
      intro α r a b h
      obtain ⟨f, ⟨hfp, hfe⟩, hu⟩ := D2_initial_P_E r a b h
      refine ⟨f, ⟨fun _ => hfp, fun _ => hfe, fun hn => absurd ⟨hE, hn⟩ hEN,
        fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩, ?_⟩
      intro g hg t
      exact hu g ⟨hg.1 hP, hg.2.1 hE⟩ t
    | false =>
      cases hNE : C.NE with
      | true =>
        refine ⟨FULL2, false, true, trivial, ?_⟩
        intro α r a b h
        obtain ⟨f, ⟨hfp, hfn⟩, hu⟩ := FULL2_initial_P_NE r a b
        refine ⟨f, ⟨fun _ => hfp, fun e => (not_both hE e).elim, fun _ => hfn,
          fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩, ?_⟩
        intro g hg t
        exact hu g ⟨hg.1 hP, hg.2.2.1 hNE⟩ t
      | false =>
        refine ⟨D2, false, true, D2_witness, ?_⟩
        intro α r a b h
        obtain ⟨f, hfp, hu⟩ := two_element_pointed_map_unique a b false true (by decide)
        refine ⟨f, ⟨fun _ => hfp, fun e => (not_both hE e).elim, fun e => (not_both hNE e).elim,
          fun e => (not_both hI e).elim, fun e => (not_both hS e).elim⟩, ?_⟩
        intro g hg t
        exact hu g (hg.1 hP) t

/-- The same, listed: exactly `{P}`, `{P,E}` and `{P,NE}`. Decided over the 32 classes. -/
theorem admits_primary_exactly (C : MClass) :
    C.AdmitsPrimary ↔ (C = classP ∨ C = classPE ∨ C = classPNE) := by
  rw [admits_primary_iff]
  obtain ⟨p, e, n, i, s⟩ := C
  cases p <;> cases e <;> cases n <;> cases i <;> cases s <;> decide

/-- **Over the secondary object class, on every carrier: a class leaves some irreflexive
two-element candidate initial exactly when it contains P, does not contain S, and does not
contain both E and NE.** I is free there, because the point-preserving map out of a
candidate into an irreflexive object is injective. -/
theorem admits_secondary_iff (C : MClass) :
    C.AdmitsSecondary ↔ (C.P = true ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true)) := by
  constructor
  · intro ⟨r0, a0, b0, hi0, h, hinit⟩
    have hS : C.S = false := by
      cases hs : C.S with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨hi3, h3, hno⟩ := no_surjection_onto_three_irrefl
        obtain ⟨f, hf, _⟩ := hinit (Fin 3) ThreeChain hi3 0 1 h3
        exact hno f (hf.2.2.2.2 hs)
    have hP : C.P = true := by
      cases hp : C.P with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨hirr, hobj, f1, f2, ⟨t, hne⟩, he1, he2, hn1, hn2, hi1, hi2⟩ :=
          two_irrefl_copies_not_unique r0 hi0 a0 b0 h
        obtain ⟨f, _, hu⟩ :=
          hinit (Bool × Bool) (Doubled r0) hirr (a0, false) (b0, false) hobj
        have c1 : C.Cond r0 a0 b0 (Doubled r0) (a0, false) (b0, false) f1 :=
          ⟨fun e => (not_both hp e).elim, fun _ => he1, fun _ => hn1,
           fun _ => hi1, fun e => (not_both hS e).elim⟩
        have c2 : C.Cond r0 a0 b0 (Doubled r0) (a0, false) (b0, false) f2 :=
          ⟨fun e => (not_both hp e).elim, fun _ => he2, fun _ => hn2,
           fun _ => hi2, fun e => (not_both hS e).elim⟩
        exact hne ((hu f1 c1 t).trans (hu f2 c2 t).symm)
    refine ⟨hP, hS, fun ⟨hE, hNE⟩ => ?_⟩
    obtain ⟨fD, hfD, _⟩ := hinit Bool D2 D2_irrefl false true D2_witness
    obtain ⟨fS, hfS, _⟩ := hinit Bool S2 S2_irrefl false true (Or.inl ⟨rfl, rfl⟩)
    have hpD : PreservesPoints fD a0 b0 false true := hfD.1 hP
    have heD : PreservesEdges r0 D2 fD := hfD.2.1 hE
    have hpS : PreservesPoints fS a0 b0 false true := hfS.1 hP
    have hnS : PreservesNonEdges r0 S2 fS := hfS.2.2.1 hNE
    have hrev : ¬ r0 b0 a0 := fun hr => by
      have hd : D2 (fD b0) (fD a0) := heD b0 a0 hr
      rw [hpD.1, hpD.2] at hd
      exact Bool.noConfusion hd.1
    have hs : ¬ S2 (fS b0) (fS a0) := hnS b0 a0 hrev
    rw [hpS.1, hpS.2] at hs
    exact hs (Or.inr ⟨rfl, rfl⟩)
  · intro ⟨hP, hS, hEN⟩
    cases hE : C.E with
    | true =>
      refine ⟨D2, false, true, D2_irrefl, D2_witness, ?_⟩
      intro α r hi a b h
      obtain ⟨f, ⟨hfp, hfe, hfi⟩, hu⟩ := D2_initial_P_E_I_irrefl r hi a b h
      refine ⟨f, ⟨fun _ => hfp, fun _ => hfe, fun hn => absurd ⟨hE, hn⟩ hEN,
        fun _ => hfi, fun e => (not_both hS e).elim⟩, ?_⟩
      intro g hg t
      exact hu g ⟨hg.1 hP, hg.2.1 hE, pointed_map_injective_of_irrefl hi h false true
        (by decide) g (hg.1 hP)⟩ t
    | false =>
      cases hNE : C.NE with
      | true =>
        refine ⟨S2, false, true, S2_irrefl, Or.inl ⟨rfl, rfl⟩, ?_⟩
        intro α r hi a b h
        obtain ⟨f, ⟨hfp, hfn, hfi⟩, hu⟩ := S2_initial_P_NE_I_irrefl r hi a b h
        refine ⟨f, ⟨fun _ => hfp, fun e => (not_both hE e).elim, fun _ => hfn,
          fun _ => hfi, fun e => (not_both hS e).elim⟩, ?_⟩
        intro g hg t
        exact hu g ⟨hg.1 hP, hg.2.2.1 hNE, pointed_map_injective_of_irrefl hi h false true
          (by decide) g (hg.1 hP)⟩ t
      | false =>
        refine ⟨D2, false, true, D2_irrefl, D2_witness, ?_⟩
        intro α r hi a b h
        obtain ⟨f, ⟨hfp, hfi⟩, hu⟩ :=
          two_element_initial_P_I_irrefl r hi a b h false true (by decide)
        refine ⟨f, ⟨fun _ => hfp, fun e => (not_both hE e).elim, fun e => (not_both hNE e).elim,
          fun _ => hfi, fun e => (not_both hS e).elim⟩, ?_⟩
        intro g hg t
        exact hu g ⟨hg.1 hP, pointed_map_injective_of_irrefl hi h false true
          (by decide) g (hg.1 hP)⟩ t

/-- The same, listed: exactly `{P}`, `{P,E}`, `{P,NE}`, `{P,I}`, `{P,E,I}` and `{P,NE,I}`.
Decided over the 32 classes. -/
theorem admits_secondary_exactly (C : MClass) :
    C.AdmitsSecondary ↔
      (C = classP ∨ C = classPE ∨ C = classPNE ∨ C = classPI ∨ C = classPEI ∨ C = classPNEI) := by
  rw [admits_secondary_iff]
  obtain ⟨p, e, n, i, s⟩ := C
  cases p <;> cases e <;> cases n <;> cases i <;> cases s <;> decide

/-! ## Bridge to the bundled statements of PointedInitiality (DER-102)

The two cells that overlap DER-102 are tied to its bundled statements by equivalences, so
the overlap is a checked identity of content and not only a shared definition of `D2` and
`S2`. The cells above keep their own proofs, which use no axiom; the direction from a cell
to the bundled form uses function extensionality through `hom_ext`. -/

/-- `Initial d2` of PointedInitiality is equivalent to the `{P,E}` cell of `D2` in the
unbundled form of the menu (the statement of `D2_initial_P_E`). -/
theorem d2_initial_iff_P_E_cell :
    Aleph.PointedRelations.Initial Aleph.PointedRelations.d2 ↔
      ∀ (α : Type) (r : α → α → Prop) (a b : α), r a b →
        ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesEdges D2 r f) ∧
          ∀ g : Bool → α, (PreservesPoints g false true a b ∧ PreservesEdges D2 r g) →
            ∀ t, g t = f t := by
  constructor
  · intro hI α r a b h
    obtain ⟨u, hu⟩ := hI ⟨α, r, a, b, h⟩
    refine ⟨u.f, ⟨⟨u.ha, u.hb⟩, u.hr⟩, ?_⟩
    intro g ⟨hp, he⟩ t
    exact congrArg
      (fun k : Aleph.PointedRelations.Hom Aleph.PointedRelations.d2 ⟨α, r, a, b, h⟩ => k.f t)
      (hu ⟨g, hp.1, hp.2, he⟩)
  · intro hc T
    obtain ⟨f, ⟨hp, he⟩, hu⟩ := hc T.X T.r T.a T.b T.w
    refine ⟨⟨f, hp.1, hp.2, he⟩, ?_⟩
    intro h'
    apply Aleph.PointedRelations.hom_ext
    funext t
    exact hu h'.f ⟨⟨h'.ha, h'.hb⟩, h'.hr⟩ t

/-- `s2_no_hom_to_d2` of PointedInitiality is equivalent to the negative `{P,E}` cell of
`S2` against `D2` in the unbundled form (the statement of `S2_not_P_E_into_D2`). -/
theorem s2_no_hom_iff_P_E_cell :
    ¬ Nonempty (Aleph.PointedRelations.Hom Aleph.PointedRelations.s2 Aleph.PointedRelations.d2) ↔
      ∀ f : Bool → Bool, PreservesPoints f false true false true → ¬ PreservesEdges S2 D2 f := by
  constructor
  · intro hn f hp he
    exact hn ⟨⟨f, hp.1, hp.2, he⟩⟩
  · intro hc ⟨h⟩
    exact hc h.f ⟨h.ha, h.hb⟩ h.hr

end WitnessedDifference.MorphismClasses
