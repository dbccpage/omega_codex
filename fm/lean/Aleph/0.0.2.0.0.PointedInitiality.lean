import Aleph.«0.0.1.0.0.PointedRelations»

/-!
AuthorityEffect: None.

# Pointed initiality: unique maps out of the oriented two-point witness

AuthorityEffect: None.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, path
`lean4/Derivation/PrimitiveCats.lean` (`d2_initial`, `initials_iso`, `s2_no_hom_to_d2`,
`larger_not_initial`, `pointed_rigid`, `wideObj`, `bigObj`, `ptd_on_every_larger_carrier`)
and the audit probe `textbook/audit/probes/D/cats_probe.lean` (`wideObj0_initial`).
The audit text `textbook/audit/modules/PrimitiveCats.md` (section 11.1) lists "an initial
object's carrier is in bijection with Bool" as unformalized. This Lean 4.33 reconstruction uses the shared pointed objects and
morphisms in `Aleph.PointedRelations`.

Layer: formal distinction. A category of pointed witnessed relations, one universal
property inside it, and the exact cardinality consequence of that property. It is not a
structural obstruction, not an operational specification and not a performed witnessing,
and it says nothing about irreflexivity as a law (see the comparison below).

Admitted signature (named, not derived). An object (`PtdRel`) is a carrier `X : Type`, a
relation `r`, two designated points `a b`, and one asserted edge `w : r a b`. A morphism
(`Hom`) is a function that sends `a` to `a`, `b` to `b`, and carries `r`-edges to `r`-edges.
No irreflexivity, no symmetry, no `DecidableEq`, no choice of carrier beyond the named
objects `d2`, `s2`, `wideObj n` (carriers `Bool` and `Fin (n + 2)`). Other admission:
`S0_lean_core_host` (Lean 4.33 core as host logic). `Initial P` is: for every object `T`
there is a morphism `P -> T` and any morphism `P -> T` equals it.

Content.
* `d2_initial`: the oriented two-point object `d2` (carrier `Bool`, edge `false -> true`,
  points `false`, `true`) has exactly one morphism into every object, existence and
  uniqueness, with no irreflexivity assumed. Corollary `d2_unique_endo`.
* `s2_no_hom_to_d2` and `s2_not_initial`: the symmetric two-point object `s2` has no
  morphism to `d2`, so it is not even weakly initial.
* `larger_not_initial`: `wideObj (n + 1)` (the legacy `bigObj n` is `wideObj (n + 1)` here, both
  with carrier `Fin (n + 3)`) (carrier `Fin (n + 3)`, one edge `0 -> 1`) is not
  initial; it maps to `d2` in two distinct ways (`wideHomA`, `wideHomB`).
* `pointed_rigid`: the only endomorphism of `d2` is the identity, and the only endomorphism
  of `s2` is the identity. Restated: the legacy statement only says the two points are
  fixed; equality with `idH` is the stronger form. `swap_preserves_s2` and
  `swap_not_hom_s2` record that the swap of `Bool` preserves the relation `S2` but is not a
  morphism, so the pointing is what removes the symmetry.
* NEW relative to the legacy source: `initial_carrier_bool`. For every initial `P` there are
  maps `toBool : P.X -> Bool` and `ofBool : Bool -> P.X` with `ofBool (toBool x) = x` and
  `toBool (ofBool y) = y`, so the carrier is in bijection with `Bool`; moreover `toBool`
  sends `a` to `false` and `b` to `true`. The inverses are the unique morphisms `P -> d2`
  and `d2 -> P`; uniqueness of endomorphisms of an initial object (`initial_unique_endo`)
  gives both composites. No choice is used. `initial_a_ne_b` and `initial_edge_iff` read
  off the consequences: `a <> b` and `r x y` holds exactly when `x = a` and `y = b`.
  The matching of `a`, `b` with `false`, `true` is a normalisation: composing with
  `Bool.not` gives a bijection that swaps them. Its content is
  `initial_toBool_unique`: among functions to `Bool` that fix the points and carry edges to
  `D2`-edges, `toBool` is the only one.
* `wideObj_zero_initial` (source: `wideObj0_initial`): `wideObj 0`, on the two-point
  carrier `Fin 2`, IS initial. Correction to the legacy paper sentence "every structure from
  `ptd_on_every_larger_carrier` admits two distinct morphisms out": it fails at `n = 0`.
  `wideObj_zero_morphisms_equal` states the failure (any two morphisms out of `wideObj 0`
  are equal) and `wideObj_succ_two_distinct` states the true version for `n + 1` (a target
  with two distinct morphisms out). `wideObj_initial_iff` states: `wideObj n` is initial
  exactly when `n = 0`. `ptd_on_every_larger_carrier` and `wideObj_irrefl` restate the
  legacy carrier-existence result with the irreflexivity it was about.

Provenance: about 31 percent of code lines are identical to the legacy files (about 20
percent excluding short tactic lines). `hom_ext`, `idH`, `comp`, `Initial`, `WeaklyInitial`,
`d2_initial`, `s2_no_hom_to_d2`, `wideHomA`, `wideHomB`, `wideHomA_ne_wideHomB`,
`larger_not_initial`, `wideObj`, `wideObj_irrefl`, `d2_map_injective` and
`d2_map_not_injective_into_loop` follow the legacy text closely; `initial_carrier_bool`,
`initial_toBool_unique`, `initial_a_ne_b`, `initial_edge_iff`, `wideObj_initial_iff`,
`wideObj_zero_morphisms_equal`, `wideObj_succ_two_distinct` and the stronger `pointed_rigid`
are new here.

Difference from `D2_initial_pointed` in `lean4/TorsorAndOperations.lean`. That theorem is
existence only (an injective `f : Bool -> Bool` preserving the relation into a Boolean
relation `R`), lives on `Bool` targets given as `Bool -> Bool -> Bool` tables, and needs
the irreflexivity hypothesis `R x x = false`. Here targets are arbitrary pointed witnessed
relations on arbitrary carriers, uniqueness is part of the statement, and no irreflexivity
is used; the one-point reflexive object `loop` (fixture below) is a target. Where
irreflexivity is added, the unique map is injective, which is the extra content of the
Torsor statement; the converse fixture `d2_map_not_injective_into_loop` shows injectivity
fails without it. This module does not import TorsorAndOperations and does not re-derive
it.

Left out: the faithful-presentation category of the legacy `bigObj3`, the irreflexive and
symmetric full subcategories (`d2_initial_irrefl`, `s2_initial_sym`), and `d2Swap_initial`
(two initial objects with different presentations). Nothing is OPEN or OWED in this module.

Negative fixtures, decided or closed by explicit witnesses: `s2_no_hom_to_d2` (symmetry
breaks initiality), `wideHomA_ne_wideHomB` (a third point breaks uniqueness),
`d2_map_not_injective_into_loop` (no irreflexivity: the unique map collapses),
`swap_not_hom_s2` (an unpointed symmetry is not a morphism), `wideObj_zero_initial` against
the legacy sentence (the stated two-morphism claim has a counterexample at `n = 0`).

No minimum or lower bound is claimed in the sense of a cost: the cardinality statement is
an equivalence of carriers with `Bool` for initial objects, with task "map uniquely into
every object", comparison class "all pointed witnessed relations on `Type`", and no cost
measure.
-/

set_option autoImplicit false

namespace Aleph.PointedRelations

/-- Identity morphism. -/
def idH (P : PtdRel) : Hom P P := ⟨fun x => x, rfl, rfl, fun _ _ h => h⟩

/-- Composition, `g` after `h`. -/
def comp {P Q R : PtdRel} (g : Hom Q R) (h : Hom P Q) : Hom P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    fun x y hxy => g.hr _ _ (h.hr x y hxy)⟩

/-- Weak initiality: at least one morphism to every object. -/
def WeaklyInitial (P : PtdRel) : Prop := ∀ T : PtdRel, Nonempty (Hom P T)

/-- A reflexive one-point object: the self-loop target that irreflexive statements exclude. -/
def loop : PtdRel := ⟨Unit, fun _ _ => True, (), (), trivial⟩

/-- Wide object: carrier `Fin (n + 2)`, one edge `0 -> 1`, points `0` and `1`. -/
def wideObj (n : Nat) : PtdRel :=
  ⟨Fin (n + 2), fun x y => x = ⟨0, by omega⟩ ∧ y = ⟨1, by omega⟩,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨rfl, rfl⟩⟩

/-- A relation is irreflexive. -/
abbrev Irrefl {X : Type} (r : X → X → Prop) := Aleph.Relation.Irrefl r

/-- Any two parallel morphisms out of an initial object are equal. -/
theorem initial_unique {P : PtdRel} (hP : Initial P) {T : PtdRel} (h k : Hom P T) :
    h = k := by
  obtain ⟨u, hu⟩ := hP T
  exact (hu h).trans (hu k).symm

/-- Initiality transports from a pointed relation to a retract.
An isomorphism supplies the pointwise retraction used here. -/
theorem initial_of_iso {P Q : PtdRel} (initial : Initial Q)
    (to : Hom P Q) (back : Hom Q P) (left : ∀ x, back.f (to.f x) = x) :
    Initial P := by
  intro T
  obtain ⟨out, unique⟩ := initial T
  refine ⟨comp out to, fun other => ?_⟩
  apply hom_ext
  funext x
  have same := congrArg (fun h : Hom Q T => h.f (to.f x)) (unique (comp other back))
  exact (congrArg other.f (left x)).symm.trans same

/-- A decidable two-point carrier with exactly the designated directed
edge is a retract of the canonical initial object. -/
theorem initial_of_two_points (P : PtdRel) [DecidableEq P.X] (distinct : P.a ≠ P.b)
    (covers : ∀ x, x = P.a ∨ x = P.b)
    (edge : ∀ x y, P.r x y → x = P.a ∧ y = P.b) : Initial P := by
  let read (x : P.X) : Bool := if x = P.a then false else true
  let write (b : Bool) : P.X := if b then P.b else P.a
  have atA : read P.a = false := ite_eq_left rfl
  have atB : read P.b = true := ite_eq_right distinct.symm
  let to : Hom P d2 := ⟨read, atA, atB, fun x y h =>
    ⟨(congrArg read (edge x y h).1).trans atA, (congrArg read (edge x y h).2).trans atB⟩⟩
  let back : Hom d2 P := ⟨write, rfl, rfl, fun _ _ h =>
    h.1.symm ▸ h.2.symm ▸ P.w⟩
  apply initial_of_iso d2_initial to back
  intro x
  rcases covers x with eq | eq
  · subst x
    change write (read P.a) = P.a
    rw [atA]
    rfl
  · subst x
    change write (read P.b) = P.b
    rw [atB]
    rfl

/-- Every endomorphism of an initial object is the identity. -/
theorem initial_unique_endo {P : PtdRel} (hP : Initial P) (h : Hom P P) : h = idH P :=
  initial_unique hP h (idH P)

/-- `d2` has only the identity endomorphism. -/
theorem d2_unique_endo (h : Hom d2 d2) : h = idH d2 := initial_unique_endo d2_initial h

/-- Fixture: the one-point reflexive object receives the unique map from `d2`, and it
collapses the two points, so injectivity of the unique map needs irreflexivity. -/
theorem d2_map_not_injective_into_loop :
    ∃ h : Hom d2 loop, (∀ h' : Hom d2 loop, h' = h) ∧ ∃ x y : Bool, h.f x = h.f y ∧ x ≠ y := by
  obtain ⟨h, hu⟩ := d2_initial loop
  exact ⟨h, hu, false, true, rfl, by decide⟩

/-- Hence `s2` is not weakly initial and not initial. -/
theorem s2_not_initial : ¬ WeaklyInitial s2 ∧ ¬ Initial s2 :=
  ⟨fun h => s2_no_hom_to_d2 (h d2),
    fun h => s2_no_hom_to_d2 (let ⟨u, _⟩ := h d2; ⟨u⟩)⟩

/-- First morphism `wideObj (n + 1) -> d2`: the points beyond `1` go to `false`. -/
def wideHomA (n : Nat) : Hom (wideObj (n + 1)) d2 :=
  ⟨fun x => x.val == 1, rfl, rfl, by
    intro x y hxy
    rw [hxy.1, hxy.2]
    exact ⟨rfl, rfl⟩⟩

/-- Second morphism `wideObj (n + 1) -> d2`: the points beyond `1` go to `true`. -/
def wideHomB (n : Nat) : Hom (wideObj (n + 1)) d2 :=
  ⟨fun x => !(x.val == 0), rfl, rfl, by
    intro x y hxy
    rw [hxy.1, hxy.2]
    exact ⟨rfl, rfl⟩⟩

/-- The two morphisms differ at the point with index `2`. -/
theorem wideHomA_ne_wideHomB (n : Nat) : wideHomA n ≠ wideHomB n := by
  intro h
  have h2 := congrArg (fun k : Hom (wideObj (n + 1)) d2 => k.f ⟨2, by omega⟩) h
  exact Bool.noConfusion (show (false : Bool) = true from h2)

/-- A carrier with a third point is not initial. -/
theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj (n + 1)) :=
  fun h => wideHomA_ne_wideHomB n (initial_unique h (wideHomA n) (wideHomB n))

/-- The true version of the legacy sentence: out of `wideObj (n + 1)` there are two
distinct morphisms into one target. -/
theorem wideObj_succ_two_distinct (n : Nat) :
    ∃ (T : PtdRel) (h k : Hom (wideObj (n + 1)) T), h ≠ k :=
  ⟨d2, wideHomA n, wideHomB n, wideHomA_ne_wideHomB n⟩

/-- Pointed rigidity: the only endomorphism of `d2` and the only endomorphism of `s2` is the
identity. -/
theorem pointed_rigid :
    (∀ h : Hom d2 d2, h = idH d2) ∧ (∀ h : Hom s2 s2, h = idH s2) := by
  refine ⟨d2_unique_endo, ?_⟩
  intro h
  apply hom_ext
  funext t
  cases t with
  | false => exact h.ha
  | true => exact h.hb

/-- The swap of `Bool` preserves the symmetric relation `S2`. -/
theorem swap_preserves_s2 : ∀ x y : Bool, S2 x y → S2 (!x) (!y) := by
  intro x y h
  cases x <;> cases y <;> simp_all [S2]

/-- The swap is not a morphism of `s2`: the pointing removes the symmetry. -/
theorem swap_not_hom_s2 : ¬ ∃ h : Hom s2 s2, h.f = Bool.not := by
  intro ⟨h, e⟩
  have h1 : h.f false = false := h.ha
  rw [e] at h1
  exact Bool.noConfusion h1

/-- The carrier of any initial object is in bijection with `Bool`. The inverse maps are the
components of the unique morphisms `P -> d2` and `d2 -> P`; both composites are identities
because endomorphisms of an initial object are unique. The statement is an `∃` in `Prop`,
so no choice is needed. The bijection also matches the designated points. -/
theorem initial_carrier_bool {P : PtdRel} (hP : Initial P) :
    ∃ (toBool : P.X → Bool) (ofBool : Bool → P.X),
      (∀ x, ofBool (toBool x) = x) ∧ (∀ y, toBool (ofBool y) = y) ∧
      toBool P.a = false ∧ toBool P.b = true := by
  obtain ⟨u, _⟩ := hP d2
  obtain ⟨v, _⟩ := d2_initial P
  have e1 : comp v u = idH P := initial_unique_endo hP _
  have e2 : comp u v = idH d2 := d2_unique_endo _
  exact ⟨u.f, v.f, fun x => congrArg (fun k : Hom P P => k.f x) e1,
    fun y => congrArg (fun k : Hom d2 d2 => k.f y) e2, u.ha, u.hb⟩

/-- The bijection is canonical: any function `P.X -> Bool` that fixes the points and carries
edges to `D2`-edges equals any other such function. -/
theorem initial_toBool_unique {P : PtdRel} (hP : Initial P) (g k : P.X → Bool)
    (ga : g P.a = false) (gb : g P.b = true) (gr : ∀ x y, P.r x y → D2 (g x) (g y))
    (ka : k P.a = false) (kb : k P.b = true) (kr : ∀ x y, P.r x y → D2 (k x) (k y)) :
    g = k :=
  congrArg Hom.f (initial_unique hP (⟨g, ga, gb, gr⟩ : Hom P d2) ⟨k, ka, kb, kr⟩)

/-- In an initial object the two designated points differ. -/
theorem initial_a_ne_b {P : PtdRel} (hP : Initial P) : P.a ≠ P.b := by
  obtain ⟨f, _, _, _, h1, h2⟩ := initial_carrier_bool hP
  intro e
  rw [e] at h1
  exact Bool.noConfusion (h1.symm.trans h2)

/-- In an initial object the relation is exactly the asserted edge. -/
theorem initial_edge_iff {P : PtdRel} (hP : Initial P) (x y : P.X) :
    P.r x y ↔ x = P.a ∧ y = P.b := by
  obtain ⟨u, _⟩ := hP d2
  obtain ⟨v, _⟩ := d2_initial P
  have e1 : comp v u = idH P := initial_unique_endo hP _
  have e : ∀ z, v.f (u.f z) = z := fun z => congrArg (fun k : Hom P P => k.f z) e1
  constructor
  · intro hxy
    obtain ⟨hx, hy⟩ := u.hr x y hxy
    refine ⟨?_, ?_⟩
    · rw [← e x, hx]; exact v.ha
    · rw [← e y, hy]; exact v.hb
  · intro ⟨hx, hy⟩
    subst hx
    subst hy
    exact P.w

/-- The wide object on the two-point carrier `Fin 2` is initial. -/
theorem wideObj_zero_initial : Initial (wideObj 0) := by
  letI : DecidableEq (wideObj 0).X := inferInstanceAs (DecidableEq (Fin 2))
  apply initial_of_two_points (wideObj 0)
  · decide
  · change ∀ x : Fin 2, x = 0 ∨ x = 1
    decide
  · exact fun _ _ edge => edge

/-- Correction to the legacy sentence: out of `wideObj 0` any two morphisms are equal, so
"admits two distinct morphisms out" fails at `n = 0`. -/
theorem wideObj_zero_morphisms_equal (T : PtdRel) (h k : Hom (wideObj 0) T) : h = k :=
  initial_unique wideObj_zero_initial h k

/-- `wideObj n` is initial exactly when `n = 0`. -/
theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ m => exact absurd h (larger_not_initial m)
  · intro h
    subst h
    exact wideObj_zero_initial

/-- The wide object has an irreflexive relation. -/
theorem wideObj_irrefl (n : Nat) : Irrefl (wideObj n).r := by
  intro x hx
  have h : (⟨0, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := hx.1.symm.trans hx.2
  have hval : (0 : Nat) = 1 := congrArg Fin.val h
  omega

/-- Restated carrier-existence result: an irreflexive pointed witnessed relation on every
carrier `Fin (n + 2)`. Its objects are initial only for `n = 0`
(`wideObj_initial_iff`). -/
theorem ptd_on_every_larger_carrier (n : Nat) :
    ∃ P : PtdRel, P.X = Fin (n + 2) ∧ Irrefl P.r :=
  ⟨wideObj n, rfl, wideObj_irrefl n⟩

/-- The stored edge becomes a witnessed irreflexive relation when the diagonal law is supplied. -/
def witnessed (P : PtdRel) (h : Irrefl P.r) : Aleph.Relation.Witnessed P.X :=
  ⟨P.r, h, P.a, P.b, P.w⟩

theorem witnessed_endpoints (P : PtdRel) (h : Irrefl P.r) : P.a ≠ P.b :=
  Aleph.Relation.witnessed_endpoints_ne (witnessed P h)

/-- Right identity law for `PtdRel` morphisms. -/
theorem comp_idH {P Q : PtdRel} (f : Hom P Q) : comp f (idH P) = f := by
  cases f; rfl

/-- Left identity law for `PtdRel` morphisms. -/
theorem idH_comp {P Q : PtdRel} (f : Hom P Q) : comp (idH Q) f = f := by
  cases f; rfl

/-- Associativity of `PtdRel` morphism composition. -/
theorem comp_assoc {P Q R S : PtdRel} (h : Hom R S) (g : Hom Q R) (f : Hom P Q) :
    comp (comp h g) f = comp h (comp g f) := by
  cases h; cases g; cases f; rfl

/-- Isomorphism in `PtdRel`. -/
structure Iso (P Q : PtdRel) where
  to : Hom P Q
  inv : Hom Q P
  left_inv : comp inv to = idH P
  right_inv : comp to inv = idH Q

/-- Any two initial objects in `PtdRel` are uniquely isomorphic. -/
theorem initials_unique_iso {P Q : PtdRel} (hP : Initial P) (hQ : Initial Q) :
    ∃ iso : Iso P Q, ∀ iso' : Iso P Q, iso'.to = iso.to ∧ iso'.inv = iso.inv := by
  obtain ⟨f, hf⟩ := hP Q
  obtain ⟨g, hg⟩ := hQ P
  refine ⟨⟨f, g, initial_unique_endo hP (comp g f), initial_unique_endo hQ (comp f g)⟩,
    fun iso' => ⟨hf iso'.to, hg iso'.inv⟩⟩

/-- Terminality in `PtdRel`: a unique morphism from every object. -/
def Terminal (T : PtdRel) : Prop :=
  ∀ P : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

/-- The reflexive one-point object `loop` is terminal in `PtdRel`. -/
theorem loop_terminal : Terminal loop := by
  intro P
  refine ⟨⟨fun _ => (), rfl, rfl, fun _ _ _ => trivial⟩, fun h' => ?_⟩
  apply hom_ext
  funext x
  cases h'.f x
  rfl

#print axioms initial_unique
#print axioms initial_unique_endo
#print axioms initial_of_iso
#print axioms comp_idH
#print axioms idH_comp
#print axioms comp_assoc
#print axioms initials_unique_iso
#print axioms loop_terminal
#print axioms d2_unique_endo
#print axioms d2_map_not_injective_into_loop
#print axioms s2_not_initial
#print axioms wideHomA_ne_wideHomB
#print axioms larger_not_initial
#print axioms wideObj_succ_two_distinct
#print axioms pointed_rigid
#print axioms swap_preserves_s2
#print axioms swap_not_hom_s2
#print axioms initial_carrier_bool
#print axioms initial_toBool_unique
#print axioms initial_a_ne_b
#print axioms initial_edge_iff
#print axioms wideObj_zero_initial
#print axioms wideObj_zero_morphisms_equal
#print axioms wideObj_initial_iff
#print axioms wideObj_irrefl
#print axioms ptd_on_every_larger_carrier
#print axioms witnessed_endpoints

end Aleph.PointedRelations

/-! ## Public theorem axiom census -/

#print axioms Aleph.PointedRelations.d2_map_not_injective_into_loop
#print axioms Aleph.PointedRelations.d2_unique_endo
#print axioms Aleph.PointedRelations.initial_a_ne_b
#print axioms Aleph.PointedRelations.initial_carrier_bool
#print axioms Aleph.PointedRelations.initial_edge_iff
#print axioms Aleph.PointedRelations.initial_of_iso
#print axioms Aleph.PointedRelations.initial_of_two_points
#print axioms Aleph.PointedRelations.initial_toBool_unique
#print axioms Aleph.PointedRelations.initial_unique
#print axioms Aleph.PointedRelations.initial_unique_endo
#print axioms Aleph.PointedRelations.larger_not_initial
#print axioms Aleph.PointedRelations.pointed_rigid
#print axioms Aleph.PointedRelations.ptd_on_every_larger_carrier
#print axioms Aleph.PointedRelations.s2_not_initial
#print axioms Aleph.PointedRelations.swap_not_hom_s2
#print axioms Aleph.PointedRelations.swap_preserves_s2
#print axioms Aleph.PointedRelations.wideHomA_ne_wideHomB
#print axioms Aleph.PointedRelations.wideObj_initial_iff
#print axioms Aleph.PointedRelations.wideObj_irrefl
#print axioms Aleph.PointedRelations.wideObj_succ_two_distinct
#print axioms Aleph.PointedRelations.wideObj_zero_initial
#print axioms Aleph.PointedRelations.wideObj_zero_morphisms_equal
#print axioms Aleph.PointedRelations.witnessed_endpoints
