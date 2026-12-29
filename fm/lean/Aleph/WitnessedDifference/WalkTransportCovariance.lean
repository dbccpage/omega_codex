import WitnessedDifference.NaturalSectionHolonomy

/-!
# Walk transport covariance under a change of labels at every object

Core-only reconstruction from the legacy repository `proposal_fidelity_protocol_pfp`, revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, read with `git show` at that revision (the files
are outside the sparse checkout):
`pfp/infrastructure/tower_evidence/level_engine/v1/payload/walk_transport/lean/WalkTransport.lean`
(declarations `andThen`, `inverse`, `along`, `walkMeets`, `compositeExact`, `bothEnds`,
`covariance`, the fixture data `links_pos`, `walk_pos`, `regauge_pos`, `moved_pos`,
`recomposite_pos`, `moved_own_neg`, and the theorems `pos_covariance`, `pos_both_ends`,
`own_neg_both_ends`, `own_neg_covariance`; identical to
`.../level_engine/v2/lean/sources/WalkTransport.lean`), and, under both
`pfp/infrastructure/tower_evidence/level_engine/v1/payload/` and
`pfp/infrastructure/tower_research/level_engine/payload/`, the folders `walk_transport/` and
`walk_relabels/` (files `RESTATEMENT.md`, `spec.py` with `then`, `inverse`, `along`,
`both_ends`, `covariance`, `conjugated`, `compose_along`, `change_of`, `pointwise`,
`instance.json`, `expect.json`, `mutation.json`). In the legacy, `covariance` is a `Bool`
decider and `pos_covariance` re-decides it by `decide` on one supplied triangle; the legacy
states no general law.

Layer: structural obstruction (a transport law and a refused one-end change). No physical
reading; nothing about gauge fields is claimed.

Sibling in this wave: `ProjectionObstruction.Curvature.GroupPlaquetteHolonomy.pathHol_gauge`
states the same endpoint law for products of group-valued links along vertex paths; it is cited,
not imported.

Already on main and imported: `WitnessedDifference.NaturalSectionHolonomy` has walks
(`Walk`, `Walk.transport`, `transport_append`, the reverse laws), natural sections
(`transport_of_natural`) and the pointwise re-presentation `Repres` with its family
`Repres.family`, whose transports are `g_src⁻¹ ; t ; g_tgt`, and `Repres.iso_mapPair`. The
covariance of a whole walk under `Repres` is not stated there and is not a corollary of
`transport_of_natural` (that law is about a natural section, here the pairs are arbitrary).
Only the residue is carried: the walk-level covariance, a per-loop fixed-pair statement, the
forward-word statement for raw label maps, and the fixture.

Section 1, on the imported interface: `regaugeWalk` reads a walk of `D` as a walk of
`P.family` (same steps), `unregaugeWalk` reads back, and `transport_regauge` states that the
re-presented transport along any walk (forward and backward steps) is
`g_first⁻¹ ; transport ; g_last` on admissible pairs. `loopFixed_regauge_iff`: a pair is fixed by
every closed walk at `a` exactly when its image under `g a` is fixed by every closed walk of the
re-presented family.

Section 2, labels: `Word Hom a c` is a forward word of declared arrows of an arbitrary quiver
`Hom` on objects `V`, `composite t w` is the label map of the word (links taken in walk order,
first link first), `regaugeT gf gb t` puts `gb src` before and `gf tgt` after each transport.
Transports are arbitrary maps `L → L`, not required to be permutations.
`composite_regauge_intertwine` states, with the left-inverse law `gb v (gf v x) = x` only, that
`composite (regaugeT gf gb t) w (gf a y) = gf c (composite t w y)`; `composite_regauge` adds the
right-inverse law and gives the conjugation form `gf c (composite t w (gb a x))`.

Section 3, the fixture on `Fin 3` (the legacy `pos` triangle): corners `c0, c1, c2`, links
`a : c0 → c1` with images `[1, 2, 0]`, `b : c1 → c2` with `[1, 0, 2]`, `c : c2 → c0` with
`[2, 1, 0]`; the change swaps labels `0` and `1` at `c0` and is the identity at `c1`, `c2`. The
walk `a, b` composes to `[0, 2, 1]` (`tri_composite`); the moved links are `[2, 1, 0]`,
`[1, 0, 2]`, `[2, 0, 1]` (`tri_moved`), and the moved walk composes to `[2, 0, 1]`, obtained from
`composite_regauge` (`tri_recomposite`). The one-end change (legacy `own_neg`): link `a` is
moved, link `c` is left as it was, so the change at `c0` reaches one end of `c` only
(`oneEndT`). `oneEnd_open_walk_agrees`: the open walk `a, b` cannot see it (its composite is
still `g_first⁻¹ ; composite ; g_last`, as the legacy `own_neg_covariance` records), and
`oneEnd_not_regauge`: no change at all, with any maps `gf v`, `gb v` meeting the left-inverse
law, gives the one-end transports, because the closed walk `a, b, c` would then intertwine an
involution with a map whose square fixes no label (the 3-cycle `[2, 0, 1]`,
`tri_loop_composite`). This is a fixture, not a general result about
one-end changes.

Admissions: `S0_lean_core_host`; from the imported module, the supplied invertible per-arrow
maps (`PresIso` data) and the supplied object isomorphisms of `Repres`; in Section 2, the
chosen carriers (objects `V`, a quiver `Hom : V → V → Type`, labels `L`, all arbitrary
`Type`), supplied transports `t` and supplied change maps `gf`, `gb` with the inverse laws as
explicit hypotheses; in Section 3, the chosen carriers `Corner` (three corners), `TriLink`
(three links) and labels `Fin 3`, the supplied link tables and change, `DecidableEq` on
`Corner` (derived) and on `Fin 3` (core) for the `decide` fixtures, and `Nat` labels in the two
countermodels of Section 2. No choice principle is used.

Hypothesis use. On `Nat` labels with `down x = x - 1` and `up x = x + 1` (`down_up`:
`down (up x) = x`, while `up (down 0) = 1`), `left_law_needed` shows that
`composite_regauge_intertwine` and `composite_regauge` need the left-inverse law: the change
`gf = down`, `gb = up` meets only the right-inverse law and breaks both forms on a two-link
word. `right_law_needed` shows that the conjugation form needs the right-inverse law: the
change `gf = up`, `gb = down` meets only the left-inverse law and breaks it on the empty word.
`composite_congr` needs its pointwise hypothesis: the original and the one-end transports
differ, and so do their closed-walk composites (`tri_loop_fixed_point_free`,
`oneEnd_loop_involution`). `oneEnd_realized_without_inverse` shows that the left-inverse law is needed in
`oneEnd_not_regauge`: with unrelated maps `gf v`, `gb v` the one-end transports are realized.

No minimum or lower bound is claimed.

Differences from the legacy. The legacy decides `covariance` and `bothEnds` as `Bool` on one
supplied triangle (labels as `List Nat` permutations, maps composed by `List.map`/`getD`);
here the covariance is a theorem for every walk, every quiver, every label type and every
transport (permutations or not), and the triangle values are its instance, decided only for the
right-hand sides. Walks of the imported module may take arrows backwards; the forward-word
Section 2 is kept beside them because the legacy transports are label maps with no inverse
required, which `HFamily` cannot carry (its arrows are invertible `PresIso` data on the pair
bundle). The legacy refused case ("a change applied at one end of a link only") is a `Bool`
clause on a supplied changed table; here it is the stronger fixture statement that no change at
every corner whatever produces the one-end transports. Not carried: the relational encoding
and the thirteen relational clauses (`ends_given`, ..., `recomposite_given`) and their near-miss
fixtures, `walk_meets` as a clause (a `Word` meets by its type), the `walk_relabels` replay of
`research/sign_slice` and `research/convention_price` (the occupancy-3 square census member on
six labels and the recorded first moving assignment, research-tree evidence not present in this
copy) and its section-class predicate. Cited, not imported:
`ProjectionObstruction.Curvature.SU2Curvature.curvature_gauge_invariance` (one plaquette,
quaternion conjugation; here walks with two distinct ends). `WitnessedDifference.AmplitudeBridge`
(listed by one legacy map) carries integer cochains and two-path amplitudes, and nothing of it is
used here.
-/

namespace WitnessedDifference.WalkTransportCovariance

open WitnessedDifference.FamilyClosureNaturality
open WitnessedDifference.NaturalSectionHolonomy

/-! ## 1. Covariance of walk transport under re-presentation -/

section PairBundle

variable {D : HFamily}

/-- A walk of `D` read as a walk of the re-presented family: the same steps. -/
def regaugeWalk (P : Repres D) : {a b : D.Obj} → Walk D a b → Walk P.family a b
  | _, _, .nil a => .nil (D := P.family) a
  | _, _, .fwd h w => .fwd (D := P.family) h (regaugeWalk P w)
  | _, _, .bwd h w => .bwd (D := P.family) h (regaugeWalk P w)

/-- A walk of the re-presented family read back as a walk of `D`. -/
def unregaugeWalk (P : Repres D) : {a b : D.Obj} → Walk P.family a b → Walk D a b
  | _, _, .nil a => Walk.nil (D := D) a
  | _, _, .fwd h w => Walk.fwd (D := D) h (unregaugeWalk P w)
  | _, _, .bwd h w => Walk.bwd (D := D) h (unregaugeWalk P w)

/-- Every walk of the re-presented family is the reading of a walk of `D`. -/
theorem regauge_unregauge (P : Repres D) :
    ∀ {a b : D.Obj} (w : Walk P.family a b), regaugeWalk P (unregaugeWalk P w) = w
  | _, _, .nil _ => rfl
  | _, _, .fwd h w => congrArg (Walk.fwd (D := P.family) h) (regauge_unregauge P w)
  | _, _, .bwd h w => congrArg (Walk.bwd (D := P.family) h) (regauge_unregauge P w)

/-- A forward step of the re-presented family, followed by undoing `g` at its target, is
undoing `g` at its source followed by the step of `D`. -/
theorem Repres.fwd_step (P : Repres D) {a b : D.Obj} (h : D.Hom a b)
    (q : NonZeroPair (P.obs a)) :
    (P.g b).symm.mapPair ((P.family.iso a b h).mapPair q) =
      (D.iso a b h).mapPair ((P.g a).symm.mapPair q) := by
  rw [Repres.iso_mapPair, mapPair_symm_left]

/-- The same for a backward step. -/
theorem Repres.bwd_step (P : Repres D) {a b : D.Obj} (h : D.Hom a b)
    (q : NonZeroPair (P.obs b)) :
    (P.g a).symm.mapPair ((P.family.iso a b h).symm.mapPair q) =
      (D.iso a b h).symm.mapPair ((P.g b).symm.mapPair q) := by
  have e : (P.family.iso a b h).symm.mapPair q =
      (P.g a).mapPair ((D.iso a b h).symm.mapPair ((P.g b).symm.mapPair q)) := Subtype.ext rfl
  rw [e, mapPair_symm_left]

/-- Walk covariance. Along every walk from `a` to `b` (forward and backward steps), the
transport of the re-presented family is: undo `g a`, transport in `D`, apply `g b`. -/
theorem transport_regauge (P : Repres D) :
    ∀ {a b : D.Obj} (w : Walk D a b) (q : NonZeroPair (P.obs a)),
      (regaugeWalk P w).transport q =
        (P.g b).mapPair (w.transport ((P.g a).symm.mapPair q))
  | _, _, .nil _, q => (mapPair_symm_right _ q).symm
  | _, m, .fwd h w, q =>
      (transport_regauge P w _).trans
        (congrArg (fun z => (P.g m).mapPair (w.transport z)) (Repres.fwd_step P h q))
  | _, m, .bwd h w, q =>
      (transport_regauge P w _).trans
        (congrArg (fun z => (P.g m).mapPair (w.transport z)) (Repres.bwd_step P h q))

/-- Per-loop form. A pair at `a` is fixed by every closed walk of `D` at `a` exactly when its
image under `g a` is fixed by every closed walk of the re-presented family at `a`. -/
theorem loopFixed_regauge_iff (P : Repres D) (a : D.Obj) (x : NonZeroPair (D.obs a)) :
    LoopFixed D a x ↔ LoopFixed P.family a ((P.g a).mapPair x) := by
  constructor
  · intro hx w
    have e := transport_regauge P (unregaugeWalk P w) ((P.g a).mapPair x)
    rw [regauge_unregauge P w] at e
    rw [e, mapPair_symm_left, hx]
  · intro hx w
    have e := hx (regaugeWalk P w)
    rw [transport_regauge, mapPair_symm_left] at e
    have e2 := congrArg (P.g a).symm.mapPair e
    rw [mapPair_symm_left, mapPair_symm_left] at e2
    exact e2

end PairBundle

/-! ## 2. Forward words of label maps -/

/-- A forward word of declared arrows of a quiver `Hom` on objects `V`: consecutive arrows
meet by the type. -/
inductive Word {V : Type} (Hom : V → V → Type) : V → V → Type where
  | nil (a : V) : Word Hom a a
  | cons {a b c : V} (h : Hom a b) (w : Word Hom b c) : Word Hom a c

section Labels

variable {V L : Type} {Hom : V → V → Type}

/-- The composite label map of a word: the transports in walk order, first link first. -/
def composite (t : ∀ a b : V, Hom a b → L → L) : {a c : V} → Word Hom a c → L → L
  | _, _, .nil _, x => x
  | _, _, .cons h w, x => composite t w (t _ _ h x)

/-- The changed transport of a link: `gb` at its source, then the transport, then `gf` at its
target. -/
def regaugeT (gf gb : V → L → L) (t : ∀ a b : V, Hom a b → L → L) :
    ∀ a b : V, Hom a b → L → L :=
  fun a b h x => gf b (t a b h (gb a x))

/-- Pointwise equal transports have pointwise equal composites. -/
theorem composite_congr {t s : ∀ a b : V, Hom a b → L → L}
    (hts : ∀ (a b : V) (h : Hom a b) (x : L), t a b h x = s a b h x) :
    ∀ {a c : V} (w : Word Hom a c) (x : L), composite t w x = composite s w x
  | _, _, .nil _, _ => rfl
  | _, _, .cons h w, x => by
      show composite t w (t _ _ h x) = composite s w (s _ _ h x)
      rw [hts _ _ h x]
      exact composite_congr hts w (s _ _ h x)

/-- Intertwining form of walk covariance, with the left-inverse law only: the changed
composite after `gf` at the first object is `gf` at the last object after the composite. -/
theorem composite_regauge_intertwine (gf gb : V → L → L) (t : ∀ a b : V, Hom a b → L → L)
    (hl : ∀ v x, gb v (gf v x) = x) :
    ∀ {a c : V} (w : Word Hom a c) (y : L),
      composite (regaugeT gf gb t) w (gf a y) = gf c (composite t w y)
  | _, _, .nil _, _ => rfl
  | _, _, .cons h w, y => by
      show composite (regaugeT gf gb t) w (gf _ (t _ _ h (gb _ (gf _ y)))) =
        gf _ (composite t w (t _ _ h y))
      rw [hl]
      exact composite_regauge_intertwine gf gb t hl w (t _ _ h y)

/-- Walk covariance, conjugation form: for a change with two-sided inverses, the changed
composite is `gb` at the first object, then the composite, then `gf` at the last object. -/
theorem composite_regauge (gf gb : V → L → L) (t : ∀ a b : V, Hom a b → L → L)
    (hl : ∀ v x, gb v (gf v x) = x) (hr : ∀ v x, gf v (gb v x) = x)
    {a c : V} (w : Word Hom a c) (x : L) :
    composite (regaugeT gf gb t) w x = gf c (composite t w (gb a x)) := by
  have e := composite_regauge_intertwine gf gb t hl w (gb a x)
  rw [hr] at e
  exact e

end Labels

/-- One object, two loop arrows (`false`, `true`), labels `Nat`. -/
abbrev loopHom : Unit → Unit → Type := fun _ _ => Bool

/-- Loop transports: `false` sends every label to `0`, `true` sends `1` to `5` and every
other label to `0`. -/
def loopT : ∀ a b : Unit, loopHom a b → Nat → Nat :=
  fun _ _ h x => match h with
    | true => if x = 1 then 5 else 0
    | false => 0

/-- The two-link word `false, true`. -/
def loopWord : Word loopHom () () := .cons (b := ()) false (.cons (b := ()) true (.nil ()))

/-- Lowering a label by one (`0` stays `0`), the same at the one object. -/
def down (_ : Unit) (x : Nat) : Nat := x - 1

/-- Raising a label by one, the same at the one object. -/
def up (_ : Unit) (x : Nat) : Nat := x + 1

/-- `down` undoes `up`: `down v (up v x) = x` for every label. -/
theorem down_up : ∀ v x, down v (up v x) = x := fun _ x => Nat.add_sub_cancel x 1

/-- The left-inverse law is needed in `composite_regauge_intertwine` and in
`composite_regauge`: with `gf = down` and `gb = up` the right-inverse law `gf (gb x) = x` holds
(`down_up`), and both forms fail on the two-link word at label `0`. -/
theorem left_law_needed :
    composite (regaugeT down up loopT) loopWord (down () 0) ≠
        down () (composite loopT loopWord 0) ∧
      composite (regaugeT down up loopT) loopWord 0 ≠
        down () (composite loopT loopWord (up () 0)) :=
  ⟨by decide, by decide⟩

/-- The right-inverse law is needed in `composite_regauge`: with `gf = up` and `gb = down` the
left-inverse law `gb (gf x) = x` holds (`down_up`), and the conjugation form fails on the empty
word at label `0`. -/
theorem right_law_needed :
    composite (regaugeT up down loopT) (Word.nil (Hom := loopHom) ()) 0 ≠
      up () (composite loopT (Word.nil (Hom := loopHom) ()) (down () 0)) := by
  decide

/-! ## 3. The triangle fixture on three labels -/

/-- The three corners of the triangle. -/
inductive Corner where
  | c0 | c1 | c2
  deriving DecidableEq

/-- The three links `a : c0 → c1`, `b : c1 → c2`, `c : c2 → c0`. -/
inductive TriLink : Corner → Corner → Type where
  | a : TriLink .c0 .c1
  | b : TriLink .c1 .c2
  | c : TriLink .c2 .c0

/-- A label map on `Fin 3` by its images of `0`, `1`, `2`. -/
def perm3 (p q r : Fin 3) (x : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => p
  | 1 => q
  | _ => r

/-- The link transports of the legacy positive triangle. -/
def triT : ∀ u v : Corner, TriLink u v → Fin 3 → Fin 3
  | _, _, .a => perm3 1 2 0
  | _, _, .b => perm3 1 0 2
  | _, _, .c => perm3 2 1 0

/-- The change: swap labels `0` and `1` at `c0`, the identity at `c1` and `c2`. It is its own
inverse, so the same map serves as `gf` and `gb`. -/
def triGauge : Corner → Fin 3 → Fin 3
  | .c0 => perm3 1 0 2
  | .c1 => perm3 0 1 2
  | .c2 => perm3 0 1 2

/-- The walk `a, b` from `c0` to `c2`. -/
def walkAB : Word TriLink .c0 .c2 := .cons .a (.cons .b (.nil _))

/-- The closed walk `a, b, c` at `c0`. -/
def loopABC : Word TriLink .c0 .c0 := .cons .a (.cons .b (.cons .c (.nil _)))

/-- The change has two-sided inverses (it is an involution at every corner). -/
theorem triGauge_inv : ∀ v x, triGauge v (triGauge v x) = x := by
  intro v; cases v <;> decide

/-- The walk `a, b` composes to `[0, 2, 1]`. -/
theorem tri_composite : ∀ x, composite triT walkAB x = perm3 0 2 1 x := by decide

/-- The moved links: `a` becomes `[2, 1, 0]`, `b` stays `[1, 0, 2]`, `c` becomes `[2, 0, 1]`. -/
theorem tri_moved :
    (∀ x, regaugeT triGauge triGauge triT _ _ TriLink.a x = perm3 2 1 0 x) ∧
      (∀ x, regaugeT triGauge triGauge triT _ _ TriLink.b x = perm3 1 0 2 x) ∧
      (∀ x, regaugeT triGauge triGauge triT _ _ TriLink.c x = perm3 2 0 1 x) :=
  ⟨by decide, by decide, by decide⟩

/-- The moved walk `a, b` composes to `[2, 0, 1]`, from `composite_regauge`. -/
theorem tri_recomposite :
    ∀ x, composite (regaugeT triGauge triGauge triT) walkAB x = perm3 2 0 1 x := by
  intro x
  rw [composite_regauge triGauge triGauge triT triGauge_inv triGauge_inv walkAB x]
  revert x
  decide

/-- The one-end change: `a` moved by the change at `c0`, `c` left as it was, so the change at
`c0` reaches one end of `c` only. -/
def oneEndT : ∀ u v : Corner, TriLink u v → Fin 3 → Fin 3
  | _, _, .a => perm3 2 1 0
  | _, _, .b => perm3 1 0 2
  | _, _, .c => perm3 2 1 0

/-- The open walk `a, b` does not see the one-end change: its composite is still the
original composite with the change undone at `c0` and applied at `c2`. -/
theorem oneEnd_open_walk_agrees :
    ∀ x, composite oneEndT walkAB x = triGauge .c2 (composite triT walkAB (triGauge .c0 x)) := by
  decide

/-- The composite of the closed walk `a, b, c` of the original triangle is `[2, 0, 1]`. -/
theorem tri_loop_composite : ∀ x, composite triT loopABC x = perm3 2 0 1 x := by decide

/-- The closed walk `a, b, c` of the original triangle, applied twice, fixes no label (its
composite is the 3-cycle `[2, 0, 1]`, see `tri_loop_composite`). -/
theorem tri_loop_fixed_point_free :
    ∀ x, composite triT loopABC (composite triT loopABC x) ≠ x := by decide

/-- The closed walk of the one-end transports is an involution. -/
theorem oneEnd_loop_involution :
    ∀ x, composite oneEndT loopABC (composite oneEndT loopABC x) = x := by decide

/-- No change at all gives the one-end transports: for any maps `gf v`, `gb v` meeting the
left-inverse law, some link's transport differs from `gb src ; t ; gf tgt` at some label. -/
theorem oneEnd_not_regauge :
    ¬ ∃ gf gb : Corner → Fin 3 → Fin 3, (∀ v x, gb v (gf v x) = x) ∧
      ∀ (u v : Corner) (h : TriLink u v) (x : Fin 3), oneEndT u v h x = gf v (triT u v h (gb u x)) := by
  rintro ⟨gf, gb, hl, he⟩
  have hc : ∀ y, composite oneEndT loopABC (gf .c0 y) = gf .c0 (composite triT loopABC y) :=
    fun y => (composite_congr (t := oneEndT) (s := regaugeT gf gb triT) he loopABC _).trans
      (composite_regauge_intertwine gf gb triT hl loopABC y)
  have e : gf .c0 0 = gf .c0 (composite triT loopABC (composite triT loopABC 0)) := by
    rw [← hc, ← hc, oneEnd_loop_involution]
  have e2 := congrArg (gb .c0) e
  rw [hl, hl] at e2
  exact tri_loop_fixed_point_free 0 e2.symm

/-- The left-inverse law is needed in `oneEnd_not_regauge`: with `gb` the identity and `gf`
swapping `1` and `2` at `c1`, the one-end transports are `gb src ; t ; gf tgt`. -/
theorem oneEnd_realized_without_inverse :
    ∃ gf gb : Corner → Fin 3 → Fin 3,
      ∀ (u v : Corner) (h : TriLink u v) (x : Fin 3), oneEndT u v h x = gf v (triT u v h (gb u x)) :=
  ⟨fun v => match v with
    | .c1 => perm3 0 2 1
    | _ => perm3 0 1 2,
   fun _ => perm3 0 1 2,
   fun _ _ h => by cases h <;> decide⟩

end WitnessedDifference.WalkTransportCovariance
