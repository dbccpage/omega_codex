import WitnessedDifference.FamilyRelations
import WitnessedDifference.WitnessedIdentityGroupoid
import WitnessedDifference.CoherentPresentation2Groupoid

/-!
# RelatedFamily2Groupoid: heterogeneous family path 2-groupoids, WPath2 soundness, and frustrated xorObs arrow relations (DER-14401, OWE-31, OWE-32)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (`OWE-31`, `OWE-32` / Rung 6, Stage 4 Problem 2). `DER-360` (`FamilyRelations`) constructed
the free walk closure `freeClosure D` (`OWE-32`, `heterogeneous_family_closure_terms`) and the
congruence quotient closure `relatedClosure D E sound` (`OWE-31`, `family_arrow_relations_terms`)
over any heterogeneous presentation family `D : HFamily`. Stage 4 lifts `DER-360` into the
witnessed 2-groupoid setting of `DER-14300` and `DER-14400`:

1. **Syntactic path 2-groupoid (`familyPath2Groupoid D E`):** `Walk D a b` as 1-cells and lifted
   `Congruence E u v` witnesses as 2-cells form an instance of `Coherent2Groupoid` whose associator
   `Congruence.assoc` and right unitor `Congruence.rightUnit` are non-strict on raw `Walk` trees,
   inducing whiskering and horizontal-vertical interchange on both `Congruence E` and `RelatedWalk E`.
2. **`WPath` / `WPath2` bridge (`OWE-31`, `OWE-32`):** Bundling each fiber as `objPres D a : Pres`
   turns `walkIso w` into a witnessed 1-path `walkWPath w : WPath (objPres D a) (objPres D b)`
   preserving concatenation (`walkWPath_append2`) and reversal (`walkWPath_reverse2`) up to `WPath2`.
   `RespectsEquations E` holds if and only if every supplied equation `E u v` admits a witnessed
   2-path `WPath2 (walkWPath u) (walkWPath v)` (`respectsEquations_iff_wpath2`), and then every
   `Congruence E u v` yields an explicit `WPath2` witness (`congruence_to_wpath2`) while quotient
   interpretation descent matches `WPath2` soundness (`relation_descent_iff_wpath2`).
3. **Section and closed-walk loop-action preservation (`OWE-31`, `OWE-32`):** Both `freeClosure D`
   and `relatedClosure D E sound` preserve natural sections (`HIsNatural`) and preserve the exact
   set of realizable closed-walk `NonZeroPair` actions at every object
   (`relatedClosure_hom_loop_actions_iff`, `relatedClosure_closed_walk_actions_iff`), retiring
   `OWE-31` and `OWE-32` as `DISCHARGED_BY DER-14401`.
4. **Frustrated vs sound `xorObs` parallel-arrow relations:** On `xorParallelFamily` (one object on
   `xorObs`, two parallel arrows carrying `PresIso.refl xorObs` and `negIso`), collapsing the two
   parallel arrows (`xorCollapseEq`) violates `RespectsEquations`, admits zero `WPath2` between
   `walkIso` images, and obstructs `PresIso` descent to `RelatedWalk`, whereas the double-flip loop
   relation `neg ∘ neg ~ nil` (`xorDoubleFlipEq`) satisfies `RespectsEquations` and descends to
   `relatedClosure` while retaining the fixed-point-free `negIso` section obstruction.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.RelatedFamily2Groupoid

open WitnessedDifference.FamilyClosureNaturality
  (DiffObs NonZeroPair PresIso HFamily HSec HIsNatural
   mapPair_refl mapPair_trans mapPair_symm_left mapPair_symm_right)
open WitnessedDifference.NaturalSectionHolonomy
  (Walk transport_append transport_reverse_transport reverse_transport_transport)
open WitnessedDifference.PresentationIdentity
  (Pres xorObs negIso_ne_refl)
open WitnessedDifference.WitnessedIdentityGroupoid
  (WPath idPath invPath compPath WPath2 refl2 symm2 trans2
   eq_of_wpath2 wpath2_of_eq wpath2_nonempty_iff_eq
   compPath_assoc idPath_comp compPath_id compPath_inv invPath_comp
   xorPres xorNegPath)
open WitnessedDifference.FamilyRelations
  (walkIso freeClosure heterogeneous_closure_naturality Equations Congruence
   walkSetoid RelatedWalk RespectsEquations relation_descent_iff
   relatedClosure related_closure_naturality closed_walk_actions_iff)
open WitnessedDifference.CoherentPresentation2Groupoid
  (Coherent2Groupoid)

/-! ## 1. Syntactic path 2-groupoid over `HFamily` and `RelatedWalk` interchange -/

/-- Left whiskering of a walk congruence `Congruence E v1 v2` by a prefix walk `u`. -/
theorem congruence_whiskerL {D : HFamily} {E : Equations D} {a b c : D.Obj}
    (u : Walk D a b) {v1 v2 : Walk D b c} (h : Congruence E v1 v2) :
    Congruence E (u.append v1) (u.append v2) :=
  Congruence.append (Congruence.refl u) h

/-- Right whiskering of a walk congruence `Congruence E u1 u2` by a suffix walk `v`. -/
theorem congruence_whiskerR {D : HFamily} {E : Equations D} {a b c : D.Obj}
    {u1 u2 : Walk D a b} (h : Congruence E u1 u2) (v : Walk D b c) :
    Congruence E (u1.append v) (u2.append v) :=
  Congruence.append h (Congruence.refl v)

/-- Horizontal composition of walk congruences across `Walk.append`. -/
theorem congruence_hcomp {D : HFamily} {E : Equations D} {a b c : D.Obj}
    {u1 u2 : Walk D a b} {v1 v2 : Walk D b c}
    (h1 : Congruence E u1 u2) (h2 : Congruence E v1 v2) :
    Congruence E (u1.append v1) (u2.append v2) :=
  Congruence.append h1 h2

/-- Free syntactic path 2-groupoid on `(D, E)`: objects `D.Obj`, 1-cells `Walk D a b` (where
`append` is not definitionally associative or right-unital), and 2-cells `PLift (Congruence E u v)`. -/
def familyPath2Groupoid (D : HFamily) (E : Equations D) : Coherent2Groupoid.{0, 0, 0} where
  Obj := D.Obj
  Hom1 := Walk D
  Hom2 u v := PLift (Congruence E u v)
  id1 := Walk.nil
  comp1 := Walk.append
  inv1 := Walk.reverse
  id2 w := ⟨Congruence.refl w⟩
  vcomp h1 h2 := ⟨Congruence.trans h1.down h2.down⟩
  vinv h := ⟨Congruence.symm h.down⟩
  hcomp h1 h2 := ⟨Congruence.append h1.down h2.down⟩
  assoc u v w := ⟨Congruence.assoc u v w⟩
  lunitor w := ⟨Congruence.refl w⟩
  runitor w := ⟨Congruence.rightUnit w⟩
  rightInv1 w := ⟨Congruence.rightInv w⟩
  leftInv1 w := ⟨Congruence.leftInv w⟩
  vcomp_id2_left _ := rfl
  vcomp_id2_right _ := rfl
  vcomp_assoc _ _ _ := rfl
  vcomp_vinv_right _ := rfl
  vcomp_vinv_left _ := rfl
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  lunitor_natural _ := rfl
  runitor_natural _ := rfl
  assoc_natural _ _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  lunitor_id1_eq_runitor_id1 _ := rfl

/-- Left whiskering descends to `RelatedWalk.comp` on congruence classes. -/
theorem relatedWalk_whiskerL {D : HFamily} {E : Equations D} {a b c : D.Obj}
    (u : Walk D a b) {v1 v2 : Walk D b c} (h : Congruence E v1 v2) :
    RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u) (Quotient.mk (walkSetoid E b c) v1) =
      RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u) (Quotient.mk (walkSetoid E b c) v2) :=
  Quotient.sound (congruence_whiskerL u h)

/-- Right whiskering descends to `RelatedWalk.comp` on congruence classes. -/
theorem relatedWalk_whiskerR {D : HFamily} {E : Equations D} {a b c : D.Obj}
    {u1 u2 : Walk D a b} (h : Congruence E u1 u2) (v : Walk D b c) :
    RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u1) (Quotient.mk (walkSetoid E b c) v) =
      RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u2) (Quotient.mk (walkSetoid E b c) v) :=
  Quotient.sound (congruence_whiskerR h v)

/-- Horizontal-vertical interchange on `RelatedWalk` congruence chains: composing step-by-step
horizontal congruences produces the same quotient equality as composing vertically then horizontally. -/
theorem relatedWalk_interchange {D : HFamily} {E : Equations D} {a b c : D.Obj}
    {u1 u2 u3 : Walk D a b} {v1 v2 v3 : Walk D b c}
    (hu1 : Congruence E u1 u2) (hu2 : Congruence E u2 u3)
    (hv1 : Congruence E v1 v2) (hv2 : Congruence E v2 v3) :
    (Quotient.sound (congruence_hcomp hu1 hv1) :
      RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u1) (Quotient.mk (walkSetoid E b c) v1) =
        RelatedWalk.comp (Quotient.mk (walkSetoid E a b) u2) (Quotient.mk (walkSetoid E b c) v2)).trans
      (Quotient.sound (congruence_hcomp hu2 hv2)) =
      Quotient.sound (congruence_hcomp (Congruence.trans hu1 hu2) (Congruence.trans hv1 hv2)) :=
  rfl

/-! ## 2. Bundled `WPath` / `WPath2` bridge for `walkIso` and `RespectsEquations` -/

/-- Bundled presentation at object `a : D.Obj`. -/
abbrev objPres (D : HFamily) (a : D.Obj) : Pres :=
  ⟨D.car a, D.res a, D.obs a⟩

/-- Witnessed 1-path interpretation of a walk `w : Walk D a b`. -/
abbrev walkWPath {D : HFamily} {a b : D.Obj} (w : Walk D a b) :
    WPath (objPres D a) (objPres D b) :=
  walkIso w

/-- `walkIso` acts on `NonZeroPair` exactly as `Walk.transport`. -/
theorem walkWPath_mapPair {D : HFamily} :
    ∀ {a b : D.Obj} (w : Walk D a b) (p : NonZeroPair (D.obs a)),
      (walkIso w).mapPair p = w.transport p
  | _, _, .nil _, _ => rfl
  | _, _, .fwd h w, p => by
      change ((D.iso _ _ h).trans (walkIso w)).mapPair p = _
      rw [mapPair_trans]
      exact walkWPath_mapPair w _
  | _, _, .bwd h w, p => by
      change ((D.iso _ _ h).symm.trans (walkIso w)).mapPair p = _
      rw [mapPair_trans]
      exact walkWPath_mapPair w _

/-- Single-arrow walk `.fwd h (.nil b)` interprets to `D.iso a b h`. -/
theorem walkWPath_single_fwd {D : HFamily} {a b : D.Obj} (h : D.Hom a b) :
    walkIso (Walk.fwd (D := D) h (Walk.nil (D := D) b)) = D.iso a b h :=
  WitnessedDifference.PresentationIdentity.PresIso.trans_refl (D.iso a b h)

/-- `walkIso` sends walk concatenation to `PresIso.trans` (`compPath`). -/
theorem walkWPath_append_eq {D : HFamily} :
    ∀ {a b c : D.Obj} (u : Walk D a b) (v : Walk D b c),
      walkIso (u.append v) = (walkIso u).trans (walkIso v)
  | _, _, _, .nil _, v =>
      (WitnessedDifference.PresentationIdentity.PresIso.refl_trans (walkIso v)).symm
  | _, _, _, .fwd h u, v => by
      change (D.iso _ _ h).trans (walkIso (u.append v)) =
        ((D.iso _ _ h).trans (walkIso u)).trans (walkIso v)
      rw [walkWPath_append_eq u v, WitnessedDifference.PresentationIdentity.PresIso.trans_assoc]
  | _, _, _, .bwd h u, v => by
      change (D.iso _ _ h).symm.trans (walkIso (u.append v)) =
        ((D.iso _ _ h).symm.trans (walkIso u)).trans (walkIso v)
      rw [walkWPath_append_eq u v, WitnessedDifference.PresentationIdentity.PresIso.trans_assoc]

/-- Witnessed 2-path functoriality of `walkWPath` on `Walk.append`. -/
def walkWPath_append2 {D : HFamily} {a b c : D.Obj}
    (u : Walk D a b) (v : Walk D b c) :
    WPath2 (walkWPath (u.append v)) (compPath (walkWPath u) (walkWPath v)) :=
  wpath2_of_eq (walkWPath_append_eq u v)

/-- `PresIso.symm` reverses composition order. -/
theorem symm_trans_rev {X Y R S Z T : Type}
    {P : DiffObs X R} {Q : DiffObs Y S} {U : DiffObs Z T}
    (e : PresIso P Q) (f : PresIso Q U) :
    (e.trans f).symm = f.symm.trans e.symm :=
  WitnessedDifference.PresentationIdentity.PresIso.ext rfl rfl

/-- `walkIso` sends walk reversal to `PresIso.symm` (`invPath`). -/
theorem walkWPath_reverse_eq {D : HFamily} :
    ∀ {a b : D.Obj} (w : Walk D a b),
      walkIso w.reverse = (walkIso w).symm
  | _, _, .nil _ => rfl
  | _, _, .fwd h w => by
      change walkIso (w.reverse.append (.bwd h (.nil _))) =
        ((D.iso _ _ h).trans (walkIso w)).symm
      rw [walkWPath_append_eq, walkWPath_reverse_eq w, symm_trans_rev]
      rw [show walkIso (.bwd h (.nil _)) =
        (D.iso _ _ h).symm.trans (PresIso.refl (D.obs _)) from rfl,
        WitnessedDifference.PresentationIdentity.PresIso.trans_refl]
  | _, _, .bwd h w => by
      change walkIso (w.reverse.append (.fwd h (.nil _))) =
        ((D.iso _ _ h).symm.trans (walkIso w)).symm
      rw [walkWPath_append_eq, walkWPath_reverse_eq w, symm_trans_rev]
      rw [show walkIso (.fwd h (.nil _)) =
        (D.iso _ _ h).trans (PresIso.refl (D.obs _)) from rfl,
        WitnessedDifference.PresentationIdentity.PresIso.trans_refl,
        WitnessedDifference.PresentationIdentity.PresIso.symm_symm]

/-- Witnessed 2-path functoriality of `walkWPath` on `Walk.reverse`. -/
def walkWPath_reverse2 {D : HFamily} {a b : D.Obj} (w : Walk D a b) :
    WPath2 (walkWPath w.reverse) (invPath (walkWPath w)) :=
  wpath2_of_eq (walkWPath_reverse_eq w)

/-- `RespectsEquations E` holds iff every supplied equation `E u v` admits a witnessed 2-path
`WPath2` between `walkIso u` and `walkIso v` (`OWE-31`). -/
theorem respectsEquations_iff_wpath2 {D : HFamily} (E : Equations D) :
    RespectsEquations E ↔
      ∀ (a b : D.Obj) (u v : Walk D a b),
        E u v → Nonempty (WPath2 (A := objPres D a) (B := objPres D b) (walkIso u) (walkIso v)) := by
  constructor
  · intro hsound a b u v heq
    exact ⟨wpath2_of_eq (A := objPres D a) (B := objPres D b) (hsound heq)⟩
  · intro hw a b u v heq
    obtain ⟨α⟩ := hw a b u v heq
    exact eq_of_wpath2 (A := objPres D a) (B := objPres D b) α

/-- Under `RespectsEquations E`, every generated congruence `Congruence E u v` preserves `walkIso`. -/
theorem congruence_walkIso_eq {D : HFamily} {E : Equations D}
    (sound : RespectsEquations E) {a b : D.Obj} {u v : Walk D a b}
    (h : Congruence E u v) : walkIso u = walkIso v := by
  induction h with
  | given h => exact sound h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 =>
      rw [walkWPath_append_eq, walkWPath_append_eq, ih1, ih2]
  | reverse _ ih =>
      rw [walkWPath_reverse_eq, walkWPath_reverse_eq, ih]
  | rightUnit w =>
      rw [walkWPath_append_eq]
      exact WitnessedDifference.PresentationIdentity.PresIso.trans_refl _
  | assoc u v w =>
      rw [walkWPath_append_eq, walkWPath_append_eq, walkWPath_append_eq, walkWPath_append_eq]
      exact WitnessedDifference.PresentationIdentity.PresIso.trans_assoc _ _ _
  | rightInv w =>
      rw [walkWPath_append_eq, walkWPath_reverse_eq]
      exact WitnessedDifference.PresentationIdentity.PresIso.trans_symm _
  | leftInv w =>
      rw [walkWPath_append_eq, walkWPath_reverse_eq]
      exact WitnessedDifference.PresentationIdentity.PresIso.symm_trans _

/-- Every syntactic 2-cell `Congruence E u v` under `RespectsEquations E` yields a witnessed 2-path
`WPath2 (walkIso u) (walkIso v)`. -/
def congruence_to_wpath2 {D : HFamily} {E : Equations D}
    (sound : RespectsEquations E) {a b : D.Obj} {u v : Walk D a b}
    (h : Congruence E u v) :
    WPath2 (A := objPres D a) (B := objPres D b) (walkIso u) (walkIso v) :=
  wpath2_of_eq (A := objPres D a) (B := objPres D b) (congruence_walkIso_eq sound h)

/-- Witnessed 2-path characterization of quotient walk descent (`OWE-31`): `walkIso` descends
through `RelatedWalk E` up to `WPath2` iff every supplied equation in `E` has a `WPath2` witness. -/
theorem relation_descent_iff_wpath2 {D : HFamily} (E : Equations D) :
    (∃ interpret : ∀ a b, RelatedWalk E a b → WPath (objPres D a) (objPres D b),
      ∀ a b (w : Walk D a b),
        Nonempty (WPath2 (A := objPres D a) (B := objPres D b)
          (interpret a b (Quotient.mk (walkSetoid E a b) w)) (walkWPath w))) ↔
      (∀ (a b : D.Obj) (u v : Walk D a b),
        E u v → Nonempty (WPath2 (A := objPres D a) (B := objPres D b) (walkWPath u) (walkWPath v))) := by
  rw [← respectsEquations_iff_wpath2 E, ← relation_descent_iff E]
  constructor
  · rintro ⟨interpret, hw⟩
    refine ⟨interpret, fun a b w => ?_⟩
    obtain ⟨α⟩ := hw a b w
    exact eq_of_wpath2 (A := objPres D a) (B := objPres D b) α
  · rintro ⟨interpret, heq⟩
    exact ⟨interpret, fun a b w => ⟨wpath2_of_eq (A := objPres D a) (B := objPres D b) (heq a b w)⟩⟩

/-! ## 3. Naturality and closed-walk loop-action invariance for `freeClosure` and `relatedClosure` -/

/-- Summary bridge for `freeClosure D` (`OWE-32`): preserves natural sections and closed-walk
`NonZeroPair` actions across heterogeneous carriers. -/
theorem freeClosure_natural_and_loops {D : HFamily} :
    (∀ s : HSec D, HIsNatural D s ↔ HIsNatural (freeClosure D) s) ∧
    (∀ (a : D.Obj) (f : NonZeroPair (D.obs a) → NonZeroPair (D.obs a)),
      (∃ w : Walk D a a, ∀ p, w.transport p = f p) ↔
        (∃ w : Walk (freeClosure D) a a, ∀ p, w.transport p = f p)) :=
  ⟨heterogeneous_closure_naturality D, closed_walk_actions_iff D⟩

/-- Evaluating `relatedClosure` on a quotient class `[w]` transports pairs by `w.transport`. -/
theorem relatedClosure_iso_mk_mapPair {D : HFamily} {E : Equations D}
    (sound : RespectsEquations E) {a b : D.Obj} (w : Walk D a b)
    (p : NonZeroPair (D.obs a)) :
    ((relatedClosure D E sound).iso a b (Quotient.mk (walkSetoid E a b) w)).mapPair p =
      w.transport p :=
  walkWPath_mapPair w p

/-- `relatedClosure D E sound` realizes on its hom-loops `(relatedClosure D E sound).Hom a a` the
exact same `NonZeroPair` actions as closed walks `Walk D a a` (`OWE-31`). -/
theorem relatedClosure_hom_loop_actions_iff (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj)
    (f : NonZeroPair (D.obs a) → NonZeroPair (D.obs a)) :
    (∃ w : Walk D a a, ∀ p, w.transport p = f p) ↔
      (∃ q : (relatedClosure D E sound).Hom a a,
        ∀ p, ((relatedClosure D E sound).iso a a q).mapPair p = f p) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Quotient.mk (walkSetoid E a a) w,
      fun p => (relatedClosure_iso_mk_mapPair sound w p).trans (hw p)⟩
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro w hw
    exact ⟨w, fun p => (relatedClosure_iso_mk_mapPair sound w p).symm.trans (hw p)⟩

/-- Every multi-step walk in `Walk (relatedClosure D E sound) a b` has a representing base walk in
`Walk D a b` with the identical `NonZeroPair` transport map. -/
theorem relatedClosure_walk_to_base {D : HFamily} {E : Equations D}
    (sound : RespectsEquations E) :
    ∀ {a b : D.Obj} (W : Walk (relatedClosure D E sound) a b),
      ∃ w : Walk D a b, ∀ p : NonZeroPair (D.obs a), w.transport p = W.transport p
  | a, _, .nil _ => ⟨.nil a, fun _ => rfl⟩
  | a, c, .fwd (b := b) q W => by
      let b0 : D.Obj := b
      obtain ⟨wRest, hRest⟩ := relatedClosure_walk_to_base sound (a := b0) (b := c) W
      revert q
      intro (q : RelatedWalk E a b0)
      refine Quotient.inductionOn q ?_
      intro (wHead : Walk D a b0)
      refine ⟨wHead.append wRest, fun p => ?_⟩
      rw [transport_append, hRest]
      change W.transport (wHead.transport p) =
        W.transport (((relatedClosure D E sound).iso a b0
          (Quotient.mk (walkSetoid E a b0) wHead)).mapPair p)
      rw [relatedClosure_iso_mk_mapPair sound wHead p]
  | a, c, .bwd (a := b) q W => by
      let b0 : D.Obj := b
      obtain ⟨wRest, hRest⟩ := relatedClosure_walk_to_base sound (a := b0) (b := c) W
      revert q
      intro (q : RelatedWalk E b0 a)
      refine Quotient.inductionOn q ?_
      intro (wHead : Walk D b0 a)
      refine ⟨wHead.reverse.append wRest, fun p => ?_⟩
      rw [transport_append, hRest]
      have hrev :
          (((relatedClosure D E sound).iso b0 a
            (Quotient.mk (walkSetoid E b0 a) wHead)).symm).mapPair p =
            wHead.reverse.transport p := by
        change (walkIso wHead).symm.mapPair p = wHead.reverse.transport p
        rw [← walkWPath_reverse_eq wHead]
        exact walkWPath_mapPair wHead.reverse p
      change W.transport (wHead.reverse.transport p) =
        W.transport ((((relatedClosure D E sound).iso b0 a
          (Quotient.mk (walkSetoid E b0 a) wHead)).symm).mapPair p)
      rw [hrev]

/-- `relatedClosure D E sound` preserves the full set of closed-walk `NonZeroPair` actions under
multi-step walks `Walk (relatedClosure D E sound) a a` (`OWE-31`). -/
theorem relatedClosure_closed_walk_actions_iff (D : HFamily) (E : Equations D)
    (sound : RespectsEquations E) (a : D.Obj)
    (f : NonZeroPair (D.obs a) → NonZeroPair (D.obs a)) :
    (∃ w : Walk D a a, ∀ p, w.transport p = f p) ↔
      (∃ W : Walk (relatedClosure D E sound) a a, ∀ p, W.transport p = f p) := by
  constructor
  · rintro ⟨w, hw⟩
    let q : (relatedClosure D E sound).Hom a a := Quotient.mk (walkSetoid E a a) w
    refine ⟨Walk.fwd (D := relatedClosure D E sound) q (Walk.nil (D := relatedClosure D E sound) a), ?_⟩
    intro p
    exact (relatedClosure_iso_mk_mapPair sound w p).trans (hw p)
  · rintro ⟨W, hW⟩
    obtain ⟨w, hw⟩ := relatedClosure_walk_to_base sound W
    exact ⟨w, fun p => (hw p).trans (hW p)⟩

/-! ## 4. Frustrated vs sound `xorObs` parallel-arrow witnesses (`OWE-31`) -/

/-- One-object two-arrow heterogeneous family on `xorObs`: arrow `false` carries `idPath xorPres`
(`PresIso.refl xorObs`) and arrow `true` carries `xorNegPath` (`negIso`). -/
abbrev xorParallelFamily : HFamily where
  Obj := Unit
  car _ := Bool
  res _ := Bool
  obs _ := xorObs
  Hom _ _ := Bool
  iso _ _ b := if b then xorNegPath else idPath xorPres

/-- Single-step identity walk on `xorParallelFamily`. -/
def xorIdArrowWalk : Walk xorParallelFamily () () :=
  Walk.fwd (D := xorParallelFamily) (a := ()) (b := ()) false (Walk.nil (D := xorParallelFamily) ())

/-- Single-step carrier-negation walk on `xorParallelFamily`. -/
def xorNegArrowWalk : Walk xorParallelFamily () () :=
  Walk.fwd (D := xorParallelFamily) (a := ()) (b := ()) true (Walk.nil (D := xorParallelFamily) ())

/-- Frustrated arrow relation identifying `xorNegArrowWalk` with `xorIdArrowWalk`. -/
def xorCollapseEq : Equations xorParallelFamily
  | (), (), u, v => u = xorNegArrowWalk ∧ v = xorIdArrowWalk

/-- Sound involutive loop relation identifying `xorNegArrowWalk.append xorNegArrowWalk` with `nil`. -/
def xorDoubleFlipEq : Equations xorParallelFamily
  | (), (), u, v =>
      u = xorNegArrowWalk.append xorNegArrowWalk ∧
      v = Walk.nil (D := xorParallelFamily) ()

theorem walkIso_xorIdArrowWalk :
    walkIso xorIdArrowWalk = idPath xorPres :=
  walkWPath_single_fwd (D := xorParallelFamily) (a := ()) (b := ()) false

theorem walkIso_xorNegArrowWalk :
    walkIso xorNegArrowWalk = xorNegPath :=
  walkWPath_single_fwd (D := xorParallelFamily) (a := ()) (b := ()) true

/-- `xorCollapseEq` violates `RespectsEquations` because `walkIso` distinguishes `xorNegPath` from
`idPath xorPres`. -/
theorem not_respectsEquations_xorCollapseEq :
    ¬ RespectsEquations xorCollapseEq := by
  intro hsound
  have heq : walkIso xorNegArrowWalk = walkIso xorIdArrowWalk :=
    hsound ⟨rfl, rfl⟩
  rw [walkIso_xorNegArrowWalk, walkIso_xorIdArrowWalk] at heq
  exact negIso_ne_refl heq

/-- No witnessed 2-path exists between `walkIso xorNegArrowWalk` and `walkIso xorIdArrowWalk`, and
no `PresIso` interpretation on `RelatedWalk xorCollapseEq` extends `walkIso`. -/
theorem xorCollapseEq_no_wpath2_and_no_descent :
    (WPath2 (A := xorPres) (B := xorPres) (walkIso xorNegArrowWalk) (walkIso xorIdArrowWalk) → False) ∧
    ¬ (∃ interpret : ∀ a b, RelatedWalk xorCollapseEq a b →
          PresIso (xorParallelFamily.obs a) (xorParallelFamily.obs b),
        ∀ a b (w : Walk xorParallelFamily a b),
          interpret a b (Quotient.mk (walkSetoid xorCollapseEq a b) w) = walkIso w) := by
  refine ⟨?_, ?_⟩
  · intro α
    have heq : walkIso xorNegArrowWalk = walkIso xorIdArrowWalk :=
      eq_of_wpath2 (A := xorPres) (B := xorPres) α
    rw [walkIso_xorNegArrowWalk, walkIso_xorIdArrowWalk] at heq
    exact negIso_ne_refl heq
  · intro hdesc
    exact not_respectsEquations_xorCollapseEq ((relation_descent_iff xorCollapseEq).mp hdesc)

/-- `xorDoubleFlipEq` satisfies `RespectsEquations` because `xorNegPath.trans xorNegPath` equals
`idPath xorPres`. -/
theorem respectsEquations_xorDoubleFlipEq :
    RespectsEquations xorDoubleFlipEq := by
  rintro ⟨⟩ ⟨⟩ u v ⟨rfl, rfl⟩
  rw [walkWPath_append_eq, walkIso_xorNegArrowWalk]
  apply WitnessedDifference.PresentationIdentity.PresIso.ext
  · funext b; cases b <;> rfl
  · funext r; cases r <;> rfl

/-- `xorNegPath` moves every admissible `NonZeroPair xorObs`. -/
theorem xorNegPath_moves_pair (p : NonZeroPair xorObs) :
    xorNegPath.mapPair p ≠ p := by
  rcases p with ⟨⟨x, y⟩, hnz⟩
  intro h
  have h1 : (!x) = x := congrArg (fun q : NonZeroPair xorObs => q.val.1) h
  cases x <;> exact Bool.noConfusion h1

/-- Even under the sound double-flip quotient `relatedClosure xorParallelFamily xorDoubleFlipEq`,
no natural section exists because `xorNegPath` moves every admissible pair. -/
theorem xorDoubleFlip_relatedClosure_no_section :
    ¬ ∃ s : HSec (relatedClosure xorParallelFamily xorDoubleFlipEq respectsEquations_xorDoubleFlipEq),
        HIsNatural (relatedClosure xorParallelFamily xorDoubleFlipEq respectsEquations_xorDoubleFlipEq) s := by
  rintro ⟨s, hs⟩
  have hbase : HIsNatural xorParallelFamily s :=
    (related_closure_naturality xorParallelFamily xorDoubleFlipEq
      respectsEquations_xorDoubleFlipEq s).mpr hs
  exact xorNegPath_moves_pair (s ()) (hbase () () true)

end WitnessedDifference.RelatedFamily2Groupoid
