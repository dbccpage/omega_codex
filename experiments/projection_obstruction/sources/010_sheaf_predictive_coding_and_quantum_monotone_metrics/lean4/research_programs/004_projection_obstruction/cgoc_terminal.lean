/-
  CGOC packet — Setting G0: saturation, proper refinement, strictness;
  Setting G1: the Progress-or-Terminal theorem.

  Packet: CGOC-20260730 (Counterexample-Guided Observer Completion). Frozen
  statements:
  research/proof_packets/cgoc_counterexample_guided_observer_completion/001_frozen_formal_statements.md

  Contents (frozen labels):
    G0a  `witnessUpdate_congr`             — update respects RelEq seeds.
    G0b  `updateFold_congr`                — folds respect RelEq seeds.
    G0c  `strictAt_congr`                  — strictness respects RelEq seeds.
    G0d  `not_strictAt_iff`                — non-strict ⟺ pointwise no-op.
    G0e  `not_saturated_iff_exists_strictAt`
    G0f  `properSub_iff_strictAt`
    G0g  `witnessUpdate_preserves_bI_lower`
    G0h  `updateFold_preserves_bI_lower`
    G1a  `saturated_sub_bI`                — saturation lands inside B_I.
    G1b  `bI_saturated`                    — B_I itself is saturated.
    G1c  `terminal_iff_target`             — BOXED: Saturated ⟺ E = B_I,
                                             relative to Sub (bI M d) E.
    G1d  `residual_yields_strict_witness`  — BOXED: any residual produces a
                                             contextual witness that makes the
                                             update properly strict.
    G1e  `progress_or_terminal`            — the classical dichotomy.
    G1f  `terminal_excludes_progress`      — the dichotomy is exclusive.

  Estate anchors (cite, not rebrand): `witnessUpdate`, `updateFold`, `bI` and
  their laws are owned by WGOC-20260730 Settings W0/W3/W4; `core`, `Sub`,
  `RelEq`, `sub_core_of_invariant`, `not_forall'` by PCC-20260730 Settings A/D.

  AuthorityEffect: None. Saturation is a diagnostic fixed-point property of a
  declared observer relative to a declared probe universe; it licenses
  nothing, promotes nothing, and explains no genesis.
-/
-- Imports the WGOC modules whose theorems this packet actually cites, NOT
-- the `004_wgoc_core` aggregator. Deliberate (round-1 repair): the
-- aggregator also pulls sibling round-4 work that this packet neither uses
-- nor audits, so depending on it would couple CGOC's build to churn in
-- statements it makes no claim about.
import «004_wgoc_convergence»

namespace CGOC

open PCC WGOC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## Setting G0 — definitions -/

/-- Proper (strict) containment of relations: `R ⊆ S` and some pair of `S`
is missing from `R`. -/
def ProperSub (R S : X → X → Prop) : Prop :=
  Sub R S ∧ ∃ x y, S x y ∧ ¬ R x y

/-- **Saturation.** No admitted probe refines the observer any further: every
witness update is a pointwise no-op. This is the packet's terminality
predicate, and it is EXPLICITLY relative to the admitted probe family `d` —
see Setting G4 for the relative form and its fences. -/
def Saturated (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) : Prop :=
  ∀ i, RelEq (witnessUpdate M (d i) E) E

/-- Probe `i` is strict at `E` when its update genuinely drops a pair. -/
def strictAt (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (i : I) : Prop :=
  ∃ x y, E x y ∧ ¬ witnessUpdate M (d i) E x y

/-! ## Setting G0 — the congruence toolkit -/

/-- **G0a.** The witness update respects pointwise equality of seeds. -/
theorem witnessUpdate_congr {O' : Type w} (M : MAction C X) (p : X → O')
    {E E' : X → X → Prop} (h : RelEq E E') :
    RelEq (witnessUpdate M p E) (witnessUpdate M p E') :=
  core_congr M (interRel_congr h (fun _ _ => Iff.rfl))

/-- **G0b.** Folds respect pointwise equality of seeds. -/
theorem updateFold_congr (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) {E E' : X → X → Prop}, RelEq E E' →
      RelEq (updateFold M d E l) (updateFold M d E' l)
  | [], _, _, h => h
  | i :: l, _, _, h =>
    updateFold_congr M d l (witnessUpdate_congr M (d i) h)

/-- **G0c.** Strictness respects pointwise equality of seeds. -/
theorem strictAt_congr (M : MAction C X) (d : (i : I) → X → O i)
    {E E' : X → X → Prop} (h : RelEq E E') (i : I) :
    strictAt M d E i ↔ strictAt M d E' i := by
  constructor
  · intro hs
    match hs with
    | ⟨x, y, hxy, hn⟩ =>
      exact ⟨x, y, (h x y).mp hxy,
        fun hu => hn ((witnessUpdate_congr M (d i) h x y).mpr hu)⟩
  · intro hs
    match hs with
    | ⟨x, y, hxy, hn⟩ =>
      exact ⟨x, y, (h x y).mpr hxy,
        fun hu => hn ((witnessUpdate_congr M (d i) h x y).mp hu)⟩

/-- **G0d.** A non-strict step IS a pointwise no-op. Deflation (W3b) gives
`U ⊆ E` unconditionally, so "no dropped pair" is exactly the missing
inclusion. This is the lemma that makes strictness the ONLY way a fold can
move — the load-bearing fact behind compression (Setting G2). -/
theorem not_strictAt_iff (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (i : I) :
    ¬ strictAt M d E i ↔ RelEq (witnessUpdate M (d i) E) E := by
  constructor
  · intro hns x y
    constructor
    · intro h
      exact witnessUpdate_sub M (d i) E x y h
    · intro hE
      apply Classical.byContradiction
      intro hn
      exact hns ⟨x, y, hE, hn⟩
  · intro h hs
    match hs with
    | ⟨x, y, hE, hn⟩ => exact hn ((h x y).mpr hE)

/-- **G0e.** Unsaturation is exactly the existence of a strict probe. -/
theorem not_saturated_iff_exists_strictAt (M : MAction C X)
    (d : (i : I) → X → O i) (E : X → X → Prop) :
    ¬ Saturated M d E ↔ ∃ i, strictAt M d E i := by
  constructor
  · intro hns
    match not_forall' hns with
    | ⟨i, hi⟩ =>
      refine ⟨i, ?_⟩
      apply Classical.byContradiction
      intro hn
      exact hi ((not_strictAt_iff M d E i).mp hn)
  · intro hs hsat
    match hs with
    | ⟨i, x, y, hE, hn⟩ => exact hn ((hsat i x y).mpr hE)

/-- **G0f.** The update is a PROPER refinement exactly when the probe is
strict (the `Sub` half is free by deflation W3b). -/
theorem properSub_iff_strictAt (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (i : I) :
    ProperSub (witnessUpdate M (d i) E) E ↔ strictAt M d E i :=
  ⟨fun h => h.2, fun h => ⟨witnessUpdate_sub M (d i) E, h⟩⟩

/-- **G0g.** An admitted probe can never cut BELOW the admitted-universe
congruence: if `B_I ⊆ E` then `B_I ⊆ U_{d i}(E)`. This is the mechanized
content of "selectors cannot use unadmitted distinctions" (T13): every update
along the admitted family keeps the target inside the observer. -/
theorem witnessUpdate_preserves_bI_lower (M : MAction C X)
    (d : (i : I) → X → O i) {E : X → X → Prop}
    (hBE : Sub (bI M d) E) (i : I) :
    Sub (bI M d) (witnessUpdate M (d i) E) := by
  refine sub_core_of_invariant M (bI_invariant M d) ?_
  intro x y h
  refine ⟨hBE x y h, ?_⟩
  have hi := h i M.one
  rw [M.act_one, M.act_one] at hi
  exact hi

/-- **G0h.** Fold form of G0g. -/
theorem updateFold_preserves_bI_lower (M : MAction C X)
    (d : (i : I) → X → O i) :
    ∀ (l : List I) {E : X → X → Prop}, Sub (bI M d) E →
      Sub (bI M d) (updateFold M d E l)
  | [], _, hBE => hBE
  | i :: l, _, hBE =>
    updateFold_preserves_bI_lower M d l
      (witnessUpdate_preserves_bI_lower M d hBE i)

/-! ## Setting G1 — the Progress-or-Terminal theorem -/

/-- **G1a.** Saturation lands inside `B_I` — with NO lower-bound hypothesis:
if every admitted update is a no-op, the observer already respects every
admitted probe in every admitted context. -/
theorem saturated_sub_bI (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hsat : Saturated M d E) : Sub E (bI M d) :=
  fun x y hE i c => (((hsat i) x y).mpr hE c).2

/-- **G1b.** `B_I` itself is saturated (W4g re-read as terminality). -/
theorem bI_saturated (M : MAction C X) (d : (i : I) → X → O i) :
    Saturated M d (bI M d) :=
  fun i => witnessUpdate_bI_fixed M d i

/-- **G1c (BOXED — terminal iff target).** For an observer that still
contains the target (`B_I ⊆ E`), saturation IS arrival: the fixed points of
the admitted witness updates above `B_I` are exactly `B_I`.

Hypothesis accounting (round-1 correction; the round-1 docstring wrongly
claimed direction `→` needed no hypothesis): direction `→` proves a `RelEq`,
so it needs BOTH inclusions — its `Sub E (bI M d)` half is hypothesis-free
(G1a), while its `Sub (bI M d) E` half IS `hBE`. Direction `←` needs no
hypothesis at all: it transports W4g along the congruence toolkit. The
hypothesis cannot be reversed either — the mutation gate T15a refutes the
reversed form, and `T15a`'s own witness (the diagonal under a
non-separating family) is exactly what refutes the dropped-`hBE` reading of
`→`. -/
theorem terminal_iff_target (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hBE : Sub (bI M d) E) :
    Saturated M d E ↔ RelEq E (bI M d) := by
  constructor
  · intro hsat x y
    exact ⟨fun hE => saturated_sub_bI M d hsat x y hE, fun hB => hBE x y hB⟩
  · intro hEq i
    exact RelEq.trans' (witnessUpdate_congr M (d i) hEq)
      (RelEq.trans' (witnessUpdate_bI_fixed M d i) (RelEq.symm' hEq))

/-- **G1d (BOXED — every residual yields a strict contextual witness).** If
the observer has not reached the target, there is an admitted probe `i`, a
related pair `(x, y)`, and an admitted CONTEXT `c` in which `i` separates
them — and admitting that witness makes the update a PROPER refinement.

The witness is contextual: `c` ranges over the full monoid, and on carriers
where only a nonempty word separates (T3), no empty-context witness exists.
The extraction is classical (`not_forall'`, `Classical.byContradiction`);
nothing here computes the witness. -/
theorem residual_yields_strict_witness (M : MAction C X)
    (d : (i : I) → X → O i) {E : X → X → Prop}
    (hBE : Sub (bI M d) E) (hne : ¬ RelEq E (bI M d)) :
    ∃ i x y c,
      E x y ∧
      d i (M.act c x) ≠ d i (M.act c y) ∧
      ProperSub (witnessUpdate M (d i) E) E := by
  -- extract a pair with `E x y` and `¬ bI x y`
  have hpair : ∃ x y, E x y ∧ ¬ bI M d x y := by
    match not_forall' hne with
    | ⟨x, hx⟩ =>
      match not_forall' hx with
      | ⟨y, hy⟩ =>
        haveI := Classical.propDecidable (bI M d x y)
        by_cases hb : bI M d x y
        · exact absurd ⟨fun _ => hb, fun _ => hBE x y hb⟩ hy
        · haveI := Classical.propDecidable (E x y)
          by_cases he : E x y
          · exact ⟨x, y, he, hb⟩
          · exact absurd ⟨fun h => absurd h he, fun h => absurd (hBE x y h) he⟩
              hy
  match hpair with
  | ⟨x, y, hE, hnb⟩ =>
    -- extract the separating probe and context
    match not_forall' hnb with
    | ⟨i, hi⟩ =>
      match not_forall' hi with
      | ⟨c, hc⟩ =>
        refine ⟨i, x, y, c, hE, hc, witnessUpdate_sub M (d i) E, x, y, hE, ?_⟩
        intro hu
        exact hc (hu c).2

/-- **G1e (Progress-or-Terminal).** Above the target, an observer is either
saturated (terminal) or owns a strict contextual witness (progress). The
dichotomy is classical: it asserts existence, not computability, of the
witness — a searcher's failure to FIND one certifies nothing (T14). -/
theorem progress_or_terminal (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} (hBE : Sub (bI M d) E) :
    Saturated M d E ∨
      ∃ i x y c,
        E x y ∧
        d i (M.act c x) ≠ d i (M.act c y) ∧
        ProperSub (witnessUpdate M (d i) E) E := by
  haveI := Classical.propDecidable (RelEq E (bI M d))
  by_cases h : RelEq E (bI M d)
  · exact Or.inl ((terminal_iff_target M d hBE).mpr h)
  · exact Or.inr (residual_yields_strict_witness M d hBE h)

/-- **G1f.** The dichotomy is exclusive: a saturated observer refutes every
strict witness. So "terminal" and "has progress" can never be simultaneously
certified — and conflating "no witness found" with "terminal" is exactly the
unsound step T14 fences off. -/
theorem terminal_excludes_progress (M : MAction C X)
    (d : (i : I) → X → O i) {E : X → X → Prop}
    (hsat : Saturated M d E) :
    ¬ ∃ i x y c,
        E x y ∧
        d i (M.act c x) ≠ d i (M.act c y) ∧
        ProperSub (witnessUpdate M (d i) E) E := by
  intro h
  match h with
  | ⟨i, x, y, c, hE, hne, _, a, b, hab, hnab⟩ =>
    exact hnab ((hsat i a b).mpr hab)

end CGOC
