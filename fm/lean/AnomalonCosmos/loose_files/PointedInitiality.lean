/-!
# Pointed initiality: unique maps out of the oriented two-point witness

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, path
`lean4/Derivation/PrimitiveCats.lean` (`d2_initial`, `initials_iso`, `s2_no_hom_to_d2`,
`larger_not_initial`, `pointed_rigid`, `wideObj`, `bigObj`, `ptd_on_every_larger_carrier`)
and the audit probe `textbook/audit/probes/D/cats_probe.lean` (`wideObj0_initial`).
The audit text `textbook/audit/modules/PrimitiveCats.md` (section 11.1) lists "an initial
object's carrier is in bijection with Bool" as unformalized. This module is a Lean 4.33
core-only reconstruction with no import (the source imports a `PrimDiff` library).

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

namespace WitnessedDifference.PointedInitiality

/-- Pointed witnessed relation: carrier, relation, two designated points, one asserted
edge between them. -/
structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

/-- Morphism: preserves the two points and the relation. -/
structure Hom (P Q : PtdRel) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

/-- Morphisms are equal when their underlying functions are. -/
theorem hom_ext {P Q : PtdRel} {h k : Hom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

/-- Identity morphism. -/
def idH (P : PtdRel) : Hom P P := ⟨fun x => x, rfl, rfl, fun _ _ h => h⟩

/-- Composition, `g` after `h`. -/
def comp {P Q R : PtdRel} (g : Hom Q R) (h : Hom P Q) : Hom P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    fun x y hxy => g.hr _ _ (h.hr x y hxy)⟩

/-- Initiality: exactly one morphism to every object. -/
def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

/-- Weak initiality: at least one morphism to every object. -/
def WeaklyInitial (P : PtdRel) : Prop := ∀ T : PtdRel, Nonempty (Hom P T)

/-- The oriented two-point relation on `Bool`: the single edge `false -> true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- The symmetric two-point relation on `Bool`: both orientations of the edge. -/
def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

/-- The oriented two-point object. -/
def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩

/-- The symmetric two-point object, same carrier and points as `d2`. -/
def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

/-- A reflexive one-point object: the self-loop target that irreflexive statements exclude. -/
def loop : PtdRel := ⟨Unit, fun _ _ => True, (), (), trivial⟩

/-- Wide object: carrier `Fin (n + 2)`, one edge `0 -> 1`, points `0` and `1`. -/
def wideObj (n : Nat) : PtdRel :=
  ⟨Fin (n + 2), fun x y => x = ⟨0, by omega⟩ ∧ y = ⟨1, by omega⟩,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨rfl, rfl⟩⟩

/-- A relation is irreflexive. -/
def Irrefl {X : Type} (r : X → X → Prop) : Prop := ∀ x, ¬ r x x

/-- The unique-map statement: `d2` has exactly one morphism into every object, with no
irreflexivity hypothesis. -/
theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx
    subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    cases t with
    | false => exact h'.ha
    | true => exact h'.hb

/-- Any two parallel morphisms out of an initial object are equal. -/
theorem initial_unique {P : PtdRel} (hP : Initial P) {T : PtdRel} (h k : Hom P T) :
    h = k := by
  obtain ⟨u, hu⟩ := hP T
  exact (hu h).trans (hu k).symm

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

/-- With irreflexivity the unique map out of `d2` is injective. -/
theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := fun e => hT T.a (e ▸ T.w)
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd ((h.ha.symm.trans hxy).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans hxy).trans h.ha) (fun e => hne e.symm)
  · rfl

/-- There is no morphism from the symmetric two-point object to the oriented one. -/
theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  intro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have h1 : h.f true = false := hedge.1
  have h2 : h.f true = true := h.hb
  rw [h1] at h2
  exact Bool.noConfusion h2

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
  intro T
  refine ⟨⟨fun t => match t with | ⟨0, _⟩ => T.a | ⟨_ + 1, _⟩ => T.b, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx
    subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    match t with
    | ⟨0, _⟩ => exact h'.ha
    | ⟨1, _⟩ => exact h'.hb
    | ⟨n + 2, hn⟩ => exact absurd hn (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))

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

end WitnessedDifference.PointedInitiality
