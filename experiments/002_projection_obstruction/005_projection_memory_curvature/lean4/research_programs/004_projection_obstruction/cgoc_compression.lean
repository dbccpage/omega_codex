/-
  CGOC packet — Setting G2: compression of a raw fold to its strict updates,
  and the intrinsic strict-transition budget.

  Packet: CGOC-20260730. Frozen statements:
  research/proof_packets/cgoc_counterexample_guided_observer_completion/001_frozen_formal_statements.md

  Contents (frozen labels):
    G2a  `compress_allStrict`          — the compressed run is strict at
                                         EVERY stage.
    G2b  `compress_preserves_endpoint` — BOXED: a raw fold can be compressed
                                         to its strict updates without
                                         changing its endpoint.
    G2c  `compress_congr`
    G2d  `compress_eq_of_allStrict`    — on an already-strict run compression
                                         is the identity (the count is
                                         intrinsic, not an operator artifact).
    G2e  `repeat_not_strict`           — a repeated probe is never strict.
    G2f  `compress_cons_cons_repeat`   — repeats contribute zero strict moves.
    G2g  `compress_length_le`
    G2h  `allStrict_length_bound`, `allStrict_length_bound'`
                                       — the counting engine, by DIRECT list
                                         induction.
    G2i  `fold_compressed_run_bound`   — BOXED: W5c-c, INTRINSIC form.
    G2j  `raw_fold_compression`        — the headline conjunction.
         `compress_complete_reaches_bI`— the compressed complete run still
                                         lands on B_I.

  Relation to WGOC-W5c-c (declared precisely): WGOC round 3
  (`fold_strict_steps_bound`, `strict_enum_bound`) closed the row in
  ENUMERATED form — the caller SUPPLIES a strictly increasing enumeration of
  the strict indices. This module closes it in INTRINSIC form: `compress`
  COMPUTES the strict subsequence from the run itself, `compress_allStrict`
  proves that subsequence strict at every stage, `compress_preserves_endpoint`
  proves nothing was lost, and `fold_compressed_run_bound` gives the
  `|X| − k₀` budget with no enumeration hypothesis. Round 2's two named
  obligations (strict-subsequence extraction; reindexing of a List-indexed
  run) are both discharged by the single operator. The WGOC ledger is cited,
  not modified; upstreaming any wording change there is a separate reviewed
  act.

  Decidability is classical and DECLARED: `compress` branches on `strictAt`
  via `Classical.propDecidable`, so `compress` is a definable function, not
  an executable one. No claim of computability is made (the replay mirror
  recomputes the concrete instances only).

  Estate anchors: `reps`, `reps_length_le`, `reps_length_lt_of_proper` are
  PCC-20260730 Setting D; `reps_congr`, `updateFold_equivalence` are
  WGOC-20260730 round 3 (§A); `witnessUpdate_idem` is WGOC W4d.

  AuthorityEffect: None. A step budget is a diagnostic; exhausting or meeting
  it licenses nothing.
-/
import «004_cgoc_terminal»
-- `reps_congr` and `updateFold_equivalence` are WGOC round-3 (§A).
import «004_wgoc_general»

namespace CGOC

open PCC WGOC

universe u v w uI

variable {C : Type u} {X : Type v} {I : Type uI} {O : I → Type w}

/-! ## The compression operator -/

open Classical in
/-- Keep exactly the strict steps of a fold, evaluating strictness at the
stage each probe is actually admitted. Classical choice decides the branch;
this is declared in the module header (hence `noncomputable`). -/
noncomputable def compress (M : MAction C X) (d : (i : I) → X → O i) :
    (X → X → Prop) → List I → List I
  | _, [] => []
  | E, i :: l =>
    if strictAt M d E i then i :: compress M d (witnessUpdate M (d i) E) l
    else compress M d (witnessUpdate M (d i) E) l

/-- A run is strict at every stage (each admitted probe drops a pair at the
observer it is admitted against). -/
def AllStrict (M : MAction C X) (d : (i : I) → X → O i) :
    (X → X → Prop) → List I → Prop
  | _, [] => True
  | E, i :: l => strictAt M d E i ∧ AllStrict M d (witnessUpdate M (d i) E) l

theorem compress_nil (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) : compress M d E [] = [] :=
  rfl

theorem compress_cons_of_strict (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} {i : I} (hs : strictAt M d E i) (l : List I) :
    compress M d E (i :: l) = i :: compress M d (witnessUpdate M (d i) E) l := by
  simp only [compress]
  rw [if_pos hs]

theorem compress_cons_of_not_strict (M : MAction C X) (d : (i : I) → X → O i)
    {E : X → X → Prop} {i : I} (hs : ¬ strictAt M d E i) (l : List I) :
    compress M d E (i :: l) = compress M d (witnessUpdate M (d i) E) l := by
  simp only [compress]
  rw [if_neg hs]

/-! ## Congruence and structure of the compressed run -/

/-- Transport strict-at-every-stage along pointwise equality of seeds. -/
theorem AllStrict_congr (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) {E E' : X → X → Prop}, RelEq E E' →
      AllStrict M d E l → AllStrict M d E' l
  | [], _, _, _, _ => True.intro
  | i :: l, _, _, h, hAll =>
    ⟨(strictAt_congr M d h i).mp hAll.1,
     AllStrict_congr M d l (witnessUpdate_congr M (d i) h) hAll.2⟩

/-- **G2c.** Compression respects pointwise equality of seeds. -/
theorem compress_congr (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) {E E' : X → X → Prop}, RelEq E E' →
      compress M d E l = compress M d E' l
  | [], _, _, _ => rfl
  | i :: l, E, E', h => by
    by_cases hs : strictAt M d E i
    · have hs' : strictAt M d E' i := (strictAt_congr M d h i).mp hs
      rw [compress_cons_of_strict M d hs, compress_cons_of_strict M d hs',
        compress_congr M d l (witnessUpdate_congr M (d i) h)]
    · have hs' : ¬ strictAt M d E' i :=
        fun hx => hs ((strictAt_congr M d h i).mpr hx)
      rw [compress_cons_of_not_strict M d hs,
        compress_cons_of_not_strict M d hs',
        compress_congr M d l (witnessUpdate_congr M (d i) h)]

/-- **G2a.** The compressed run is strict at EVERY stage. A dropped step was
a pointwise no-op (G0d), so strictness of the survivors transports across
the removal. This is the strict-subsequence extraction that WGOC round 2
recorded as the missing obligation — here it is an operator, not a
hypothesis. -/
theorem compress_allStrict (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop), AllStrict M d E (compress M d E l)
  | [], _ => True.intro
  | i :: l, E => by
    by_cases hs : strictAt M d E i
    · rw [compress_cons_of_strict M d hs]
      exact ⟨hs, compress_allStrict M d l (witnessUpdate M (d i) E)⟩
    · rw [compress_cons_of_not_strict M d hs]
      exact AllStrict_congr M d _ ((not_strictAt_iff M d E i).mp hs)
        (compress_allStrict M d l (witnessUpdate M (d i) E))

/-- **G2b (BOXED — compression preserves the endpoint).** Folding the
compressed run lands pointwise on the raw fold's endpoint: dropping the
non-strict steps loses nothing, because a non-strict step IS a pointwise
no-op (G0d) and folds respect pointwise equality (G0b). -/
theorem compress_preserves_endpoint (M : MAction C X)
    (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop),
      RelEq (updateFold M d E (compress M d E l)) (updateFold M d E l)
  | [], _ => fun _ _ => Iff.rfl
  | i :: l, E => by
    by_cases hs : strictAt M d E i
    · rw [compress_cons_of_strict M d hs]
      exact compress_preserves_endpoint M d l (witnessUpdate M (d i) E)
    · rw [compress_cons_of_not_strict M d hs]
      refine RelEq.trans'
        (updateFold_congr M d (compress M d (witnessUpdate M (d i) E) l)
          (RelEq.symm' ((not_strictAt_iff M d E i).mp hs))) ?_
      exact compress_preserves_endpoint M d l (witnessUpdate M (d i) E)

/-- **G2d.** On an already-strict run, compression is the identity. So
`(compress M d E l).length` is a property of the RUN — the number of its
strict transitions — and not an artifact of the operator: re-compressing
changes nothing, and a fully strict run is left untouched. -/
theorem compress_eq_of_allStrict (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop), AllStrict M d E l →
      compress M d E l = l
  | [], _, _ => rfl
  | i :: l, E, hAll => by
    rw [compress_cons_of_strict M d hAll.1,
      compress_eq_of_allStrict M d l _ hAll.2]

/-- Compression is idempotent (G2a + G2d). -/
theorem compress_idem (M : MAction C X) (d : (i : I) → X → O i)
    (l : List I) (E : X → X → Prop) :
    compress M d E (compress M d E l) = compress M d E l :=
  compress_eq_of_allStrict M d _ E (compress_allStrict M d l E)

/-- **G2e.** A repeated probe is never strict: re-admitting `i` immediately
after `i` cannot drop a pair, because the update is idempotent (W4d). -/
theorem repeat_not_strict (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (i : I) :
    ¬ strictAt M d (witnessUpdate M (d i) E) i := by
  intro h
  match h with
  | ⟨x, y, hxy, hn⟩ => exact hn ((witnessUpdate_idem M (d i) E x y).mpr hxy)

/-- **G2f.** Repeats contribute zero strict moves: compressing `i :: i :: l`
is compressing `i :: l`. -/
theorem compress_cons_cons_repeat (M : MAction C X) (d : (i : I) → X → O i)
    (E : X → X → Prop) (i : I) (l : List I) :
    compress M d E (i :: i :: l) = compress M d E (i :: l) := by
  by_cases hs : strictAt M d E i
  · rw [compress_cons_of_strict M d hs, compress_cons_of_strict M d hs,
      compress_cons_of_not_strict M d (repeat_not_strict M d E i),
      compress_congr M d l (witnessUpdate_idem M (d i) E)]
  · rw [compress_cons_of_not_strict M d hs,
      compress_cons_of_not_strict M d hs,
      compress_cons_of_not_strict M d (repeat_not_strict M d E i),
      compress_congr M d l (witnessUpdate_idem M (d i) E)]

/-- **G2g.** Compression never lengthens a run. -/
theorem compress_length_le (M : MAction C X) (d : (i : I) → X → O i) :
    ∀ (l : List I) (E : X → X → Prop),
      (compress M d E l).length ≤ l.length
  | [], _ => Nat.le_refl 0
  | i :: l, E => by
    by_cases hs : strictAt M d E i
    · rw [compress_cons_of_strict M d hs]
      simp only [List.length_cons]
      exact Nat.succ_le_succ (compress_length_le M d l _)
    · rw [compress_cons_of_not_strict M d hs]
      simp only [List.length_cons]
      exact Nat.le_succ_of_le (compress_length_le M d l _)

/-! ## The counting engine -/

/-- The classical decidability instance used by the counting engine. -/
@[reducible] noncomputable def classicalRel (E : X → X → Prop) :
    DecidableRel E :=
  fun _ _ => Classical.propDecidable _

/-- **G2h (counting engine, classical instance).** A run that is strict at
every stage, from an equivalence seed, is bounded by the partition height:
`length + k₀ ≤ |X|`, stated subtraction-free against a complete listing.

DIRECT list induction: each strict stage adds at least one representative
(PCC `reps_length_lt_of_proper`), and representatives never outnumber the
listing (PCC `reps_length_le`). No `Nat` reindexing and no enumeration of
strict indices is needed — the list IS the enumeration. -/
theorem allStrict_length_bound (M : MAction C X) (d : (i : I) → X → O i)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) :
    ∀ (l : List I) (E : X → X → Prop), Equivalence E → AllStrict M d E l →
      l.length + (@reps X E (classicalRel E) xs).length ≤ xs.length
  | [], E, _, _ => by
    simp only [List.length_nil, Nat.zero_add]
    exact @reps_length_le X E (classicalRel E) xs
  | i :: l, E, hE, hAll => by
    have hUeq := witnessUpdate_equivalence M (d i) hE
    have ih := allStrict_length_bound M d xs hxs l
      (witnessUpdate M (d i) E) hUeq hAll.2
    have hlt : (@reps X E (classicalRel E) xs).length <
        (@reps X (witnessUpdate M (d i) E)
          (classicalRel (witnessUpdate M (d i) E)) xs).length := by
      match hAll.1 with
      | ⟨a, b, hab, hnab⟩ =>
        exact @reps_length_lt_of_proper X E (witnessUpdate M (d i) E)
          (classicalRel E) (classicalRel (witnessUpdate M (d i) E))
          hE hUeq (witnessUpdate_sub M (d i) E) xs hxs a b hab hnab
    simp only [List.length_cons]
    omega

/-- **G2h (public form).** The same bound with the caller's own decidability
instance on the seed, bridged by WGOC round-3 `reps_congr` (a `reps` scan
depends on the relation only up to pointwise equality). -/
theorem allStrict_length_bound' (M : MAction C X) (d : (i : I) → X → O i)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) (l : List I)
    (E : X → X → Prop) [inst : DecidableRel E]
    (hE : Equivalence E) (hAll : AllStrict M d E l) :
    l.length + (reps E xs).length ≤ xs.length := by
  have h := allStrict_length_bound M d xs hxs l E hE hAll
  have hbr : @reps X E inst xs = @reps X E (classicalRel E) xs :=
    @reps_congr X E E inst (classicalRel E) (fun _ _ => Iff.rfl) xs
  rw [hbr]
  exact h

/-- **G2i (BOXED — W5c-c, intrinsic form).** The number of STRICT transitions
of an ACTUAL raw fold run — COMPUTED by `compress`, not supplied as an
enumeration — is at most `|X| − k₀`, stated subtraction-free:

    `(compress M d E l).length + k₀ ≤ xs.length`.

Together with G2b (the compressed run has the same endpoint) and G2d (the
count is intrinsic), this is the closure of WGOC-W5c-c the operator brief
asked for: the raw fold's progress is EXACTLY its strict updates, and those
obey the partition-height budget. -/
theorem fold_compressed_run_bound (M : MAction C X) (d : (i : I) → X → O i)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) (l : List I)
    (E : X → X → Prop) [DecidableRel E] (hE : Equivalence E) :
    (compress M d E l).length + (reps E xs).length ≤ xs.length :=
  allStrict_length_bound' M d xs hxs (compress M d E l) E hE
    (compress_allStrict M d l E)

/-- **G2j (headline conjunction).** The raw-fold compression package: the
compressed run is strict everywhere, reaches the same endpoint, and obeys
the partition-height budget. -/
theorem raw_fold_compression (M : MAction C X) (d : (i : I) → X → O i)
    (xs : List X) (hxs : ∀ x : X, x ∈ xs) (l : List I)
    (E : X → X → Prop) [DecidableRel E] (hE : Equivalence E) :
    AllStrict M d E (compress M d E l) ∧
    RelEq (updateFold M d E (compress M d E l)) (updateFold M d E l) ∧
    (compress M d E l).length + (reps E xs).length ≤ xs.length :=
  ⟨compress_allStrict M d l E,
   compress_preserves_endpoint M d l E,
   fold_compressed_run_bound M d xs hxs l E hE⟩

/-- A complete raw run still reaches `B_I` after compression: W4f transported
along G2b. The learning loop may discard every non-strict step and lose
nothing of the target. -/
theorem compress_complete_reaches_bI (M : MAction C X)
    (d : (i : I) → X → O i) {l : List I} (hl : ∀ i : I, i ∈ l) :
    RelEq (updateFold M d topRel (compress M d topRel l)) (bI M d) :=
  RelEq.trans' (compress_preserves_endpoint M d l topRel)
    (updateFold_complete_eq_bI M d hl)

end CGOC
