/-
  CGOC packet — the mandatory adversarial gate T1–T15.

  Packet: CGOC-20260730. Frozen statements:
  research/proof_packets/cgoc_counterexample_guided_observer_completion/001_frozen_formal_statements.md

  Every test in the operator brief is a NAMED declaration here. Design rule
  (WGOC round-1 lesson 4 — "check that a passing check CAN fail"): no test is
  an `A == A` after unfolding; the mutation gates T15a–T15d state the MUTATED
  universal claim and REFUTE it, so each has exactly one way to pass, and
  instance tests exhibit concrete separations/violations that a wrong
  definition would break.

  Carriers (all reused from the WGOC estate, cited not rebranded):
  - `NoGo.trivM` on `Fin 3` with `pi1`/`pi2` (trivial contexts);
  - `Amp3.M`/`Amp3.probe` on `Fin 3` with the one-letter free monoid, where
    only a NONEMPTY context word separates states 1 and 2;
  - `Chain3.xs = [0, 1, 2]`, the complete listing;
  - fresh non-`Fin` carrier `Tri` for T1.

  AuthorityEffect: None. An adversarial gate is evidence about statements;
  it licenses nothing.
-/
import «004_cgoc_adaptive»
import «004_cgoc_galois»
-- Carriers reused from the WGOC estate: `Amp3` (factorization), `NoGo`
-- (nogo, via factorization), `GeneralNoGo` (general), `Chain3`
-- (convergence). Cited, not rebranded.
import «004_wgoc_factorization»

namespace CGOC

namespace Tests

open PCC WGOC WGOC.NoGo WGOC.Chain3

/-- Decidability of the total relation on the test carrier (any instance
works; `reps`/`decide` need one to elaborate). -/
instance topRelDec : DecidableRel (topRel : Fin 3 → Fin 3 → Prop) :=
  fun _ _ => isTrue True.intro

/-- The diagonal on the test carrier (reducible so `decide` sees through
it). -/
abbrev diag3 : Fin 3 → Fin 3 → Prop := fun x y => x = y

/-! ## T1 — generic arbitrary-carrier third-state no-go

WGOC round 3 proved `GeneralNoGo.no_greatest_of_three` for ANY carrier with
three distinct elements. The test instantiates it at a fresh non-`Fin`
inductive carrier — no finiteness, no decidability, no `Fin` structure — so
the genericity is exercised, not just quoted. (Cited, not re-proved.) -/

inductive Tri
  | a
  | b
  | c

/-- **T1.** The bare constraint "do not relate `Tri.a` and `Tri.b`" has no
greatest solution on the fresh three-element carrier. -/
theorem T1_generic_no_go :
    ¬ ∃ G : Tri → Tri → Prop,
        GeneralNoGo.SepPair Tri.a Tri.b G ∧
        ∀ F, GeneralNoGo.SepPair Tri.a Tri.b F → Sub F G :=
  GeneralNoGo.no_greatest_of_three Tri.a Tri.b Tri.c
    (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)

/-! ## The two-probe family (T2, T5–T9, T11, T15c carrier)

`I := Bool`, `d2 true = pi1`, `d2 false = pi2`, trivial contexts. Jointly
separating, so `bI = Δ`. -/

def d2 : Bool → Fin 3 → Bool := fun b => if b then pi1 else pi2

theorem d2_separating : JointlySeparating trivM d2 := by
  intro x y hne
  match x, y with
  | 0, 0 => exact absurd rfl hne
  | 0, 1 => exact ⟨true, (), by decide⟩
  | 0, 2 => exact ⟨false, (), by decide⟩
  | 1, 0 => exact ⟨true, (), by decide⟩
  | 1, 1 => exact absurd rfl hne
  | 1, 2 => exact ⟨true, (), by decide⟩
  | 2, 0 => exact ⟨false, (), by decide⟩
  | 2, 1 => exact ⟨true, (), by decide⟩
  | 2, 2 => exact absurd rfl hne

theorem d2_bI_diag : RelEq (bI trivM d2) diag3 :=
  (bI_eq_diagonal_iff trivM d2).mpr d2_separating

theorem mem_tf : ∀ i : Bool, i ∈ [true, false] := fun i =>
  match i with
  | true => List.mem_cons_self ..
  | false => List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-! ## T2 — terminal iff `B_I`, exercised both ways -/

/-- **T2 (positive face).** The target is terminal. -/
theorem T2_terminal_at_target : Saturated trivM d2 (bI trivM d2) :=
  bI_saturated trivM d2

/-- The seed `⊤` is strictly refinable: `pi1` drops `(0, 1)`. -/
theorem T2_strict_at_top :
    strictAt trivM d2 (topRel : Fin 3 → Fin 3 → Prop) true :=
  ⟨0, 1, True.intro, fun h => absurd (h ()).2 (by decide)⟩

/-- **T2 (negative face).** The seed `⊤` is NOT terminal — the test can
fail, and would fail if `Saturated` quantified over nothing. -/
theorem T2_not_terminal_at_top :
    ¬ Saturated trivM d2 (topRel : Fin 3 → Fin 3 → Prop) :=
  (not_saturated_iff_exists_strictAt trivM d2 topRel).mpr
    ⟨true, T2_strict_at_top⟩

/-- **T2 (the iff, negative direction).** `⊤` is not the target, and G1c
transports that to non-saturation. -/
theorem T2_top_not_target :
    ¬ RelEq (topRel : Fin 3 → Fin 3 → Prop) (bI trivM d2) :=
  fun h =>
    T2_not_terminal_at_top
      ((terminal_iff_target trivM d2 (fun _ _ _ => True.intro)).mpr h)

/-! ## The Amp3 face: contextual residuals (T3, T4, T15b carrier)

`eNow` relates states by their IMMEDIATE probe reading only. It contains
`bI`, and its residual at `(1, 2)` is separated by NO empty-context reading —
only the word `[()]` reveals it. -/

def eNow : Fin 3 → Fin 3 → Prop :=
  fun x y => Amp3.probe () x = Amp3.probe () y

theorem eNow_contains_bI : Sub (bI Amp3.M Amp3.probe) eNow :=
  fun _ _ h => h () []

theorem eNow_12 : eNow 1 2 := rfl

/-- Every `eNow`-related pair agrees at the EMPTY context (definitional —
recorded so T3's witness is provably forced into a nonempty word). -/
theorem eNow_no_immediate_witness :
    ∀ x y : Fin 3, eNow x y →
      Amp3.probe () (Amp3.M.act [] x) = Amp3.probe () (Amp3.M.act [] y) :=
  fun _ _ h => h

/-- **T3.** The residual at `(1, 2)` yields a CONTEXTUAL witness: the word
`[()]` separates what no immediate reading does, and the induced update is a
proper refinement. -/
theorem T3_contextual_witness :
    eNow 1 2 ∧
    Amp3.probe () (Amp3.M.act [()] 1) ≠ Amp3.probe () (Amp3.M.act [()] 2) ∧
    ProperSub (witnessUpdate Amp3.M (Amp3.probe ()) eNow) eNow := by
  refine ⟨rfl, Amp3.differ_later,
    witnessUpdate_sub Amp3.M (Amp3.probe ()) eNow, 1, 2, rfl, ?_⟩
  intro h
  exact Amp3.differ_later (h [()]).2

/-- **T3 (via the generic theorem).** G1d applied end-to-end at the
instance: the hypothesis `¬ RelEq eNow bI` is discharged by the very pair
the residual lives on. -/
theorem T3_via_generic :
    ∃ i x y c,
      eNow x y ∧
      Amp3.probe i (Amp3.M.act c x) ≠ Amp3.probe i (Amp3.M.act c y) ∧
      ProperSub (witnessUpdate Amp3.M (Amp3.probe i) eNow) eNow :=
  residual_yields_strict_witness Amp3.M Amp3.probe eNow_contains_bI
    (fun hEq => Amp3.differ_later (((hEq 1 2).mp rfl) () [()]))

/-- **T4.** The T3 witness makes the update GENUINELY strict (G0f both
faces). -/
theorem T4_witness_strict :
    strictAt Amp3.M Amp3.probe eNow () ∧
    ProperSub (witnessUpdate Amp3.M (Amp3.probe ()) eNow) eNow :=
  ⟨(properSub_iff_strictAt Amp3.M Amp3.probe eNow ()).mp
      T3_contextual_witness.2.2,
    T3_contextual_witness.2.2⟩

/-! ## T5/T6 — adaptive endpoint equals `B_I`; order-independence -/

/-- **T5 (fold face, W4f).** A complete raw run reaches the target. -/
theorem T5_fold_reaches_target :
    RelEq (updateFold trivM d2 topRel [true, false]) (bI trivM d2) :=
  updateFold_complete_eq_bI trivM d2 mem_tf

/-- **T5 (adaptive face, G3f).** Some progressive selector exists, and its
adaptive run saturates within the budget with endpoint exactly `B_I`. -/
theorem T5_adaptive_reaches_target :
    ∃ σ, Progressive trivM d2 σ ∧
      ∃ n, n + (reps (topRel : Fin 3 → Fin 3 → Prop) xs).length ≤ xs.length ∧
        Saturated trivM d2 (adaptRun trivM d2 σ topRel n) ∧
        RelEq (adaptRun trivM d2 σ topRel n) (bI trivM d2) :=
  ⟨greedySelector trivM d2 ⟨true⟩,
   greedySelector_progressive trivM d2 ⟨true⟩,
   adaptive_reaches_target trivM d2 xs xs_complete
     (greedySelector trivM d2 ⟨true⟩)
     (greedySelector_progressive trivM d2 ⟨true⟩)
     topRel topRel_equivalence (fun _ _ _ => True.intro)⟩

/-- **T6 (order face).** Two maximal runs in OPPOSITE discovery orders have
relation-equivalent endpoints (both are `B_I`). Routed through W4f — this
face does NOT exercise G3g; see `T6_via_g3g` below, which does. -/
theorem T6_orders_agree :
    RelEq (updateFold trivM d2 topRel [true, false])
      (updateFold trivM d2 topRel [false, true]) :=
  RelEq.trans' T5_fold_reaches_target
    (RelEq.symm'
      (updateFold_complete_eq_bI trivM d2 (fun i =>
        match i with
        | false => List.mem_cons_self ..
        | true => List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- A genuinely DIFFERENT maximal run: a different seed (`ker π₁`, already
above the target) and a shorter admitted list — one probe instead of two. -/
theorem T6_runB_eq_target :
    RelEq (updateFold trivM d2 (kerF pi1) [false]) (bI trivM d2) := by
  intro x y
  constructor
  · intro h i _
    match i with
    | true => exact (h ()).1
    | false => exact (h ()).2
  · intro h
    exact fun _ => ⟨h true (), h false ()⟩

theorem T6_runA_sub : Sub (bI trivM d2) (updateFold trivM d2 topRel [true, false]) :=
  fun x y h => (T5_fold_reaches_target x y).mpr h

theorem T6_runB_sub :
    Sub (bI trivM d2) (updateFold trivM d2 (kerF pi1) [false]) :=
  fun x y h => (T6_runB_eq_target x y).mpr h

/-- **T6 (G3g face — round-1 repair).** The frozen T6 asks for `G3g`
INSTANTIATED. Round 1 shipped only the order face above, whose proof term
never mentions `saturated_endpoints_agree`; this face routes through it.

Two maximal runs that differ in seed AND in admitted list — `topRel` folded
over `[π₁, π₂]` versus `ker π₁` folded over `[π₂]` — are both saturated and
both above the target, so G3g equates their endpoints. (G3g's own proof
goes through `B_I`, so any instantiation does; what this face adds over
`T6_orders_agree` is that the boxed declaration is actually exercised.) -/
theorem T6_via_g3g :
    RelEq (updateFold trivM d2 topRel [true, false])
      (updateFold trivM d2 (kerF pi1) [false]) :=
  saturated_endpoints_agree trivM d2 T6_runA_sub T6_runB_sub
    ((terminal_iff_target trivM d2 T6_runA_sub).mpr T5_fold_reaches_target)
    ((terminal_iff_target trivM d2 T6_runB_sub).mpr T6_runB_eq_target)

/-! ## T7/T8/T9 — the strict-transition budget and compression -/

/-- Stage 2 is also strict: after `pi1`, the probe `pi2` drops `(0, 2)`. -/
theorem strict_next_false :
    strictAt trivM d2 (witnessUpdate trivM (d2 true) topRel) false :=
  ⟨0, 2, fun _ => ⟨True.intro, rfl⟩,
   fun h => absurd (h ()).2 (by decide)⟩

/-- The compressed complete run, computed: both stages are strict, so
compression is the identity here (G2d). -/
theorem T7_compress_computed :
    compress trivM d2 topRel [true, false] = [true, false] :=
  compress_eq_of_allStrict trivM d2 [true, false] topRel
    ⟨T2_strict_at_top, strict_next_false, True.intro⟩

/-- **T7.** The strict-transition budget holds AND is attained on this run:
`2 + k₀ = 3 = |X|` with `k₀ = 1`. -/
theorem T7_bound_attained :
    (compress trivM d2 topRel [true, false]).length +
        (reps (topRel : Fin 3 → Fin 3 → Prop) xs).length = xs.length ∧
    (compress trivM d2 topRel [true, false]).length +
        (reps (topRel : Fin 3 → Fin 3 → Prop) xs).length ≤ xs.length := by
  constructor
  · rw [T7_compress_computed, topRel_reps_length xs xs_complete 0]
    rfl
  · exact fold_compressed_run_bound trivM d2 xs xs_complete
      [true, false] topRel topRel_equivalence

/-- The raw run with genuine redundancy. -/
def raw4 : List Bool := [true, true, false, false]

/-- The redundant run compresses to exactly its strict updates. -/
theorem T8_compress_raw4 :
    compress trivM d2 topRel raw4 = [true, false] := by
  show compress trivM d2 topRel (true :: true :: false :: false :: []) =
    [true, false]
  rw [compress_cons_cons_repeat trivM d2 topRel true (false :: false :: []),
    compress_cons_of_strict trivM d2 T2_strict_at_top,
    compress_cons_cons_repeat trivM d2
      (witnessUpdate trivM (d2 true) topRel) false [],
    compress_cons_of_strict trivM d2 strict_next_false]
  rfl

/-- **T8.** Compressing the redundant raw fold preserves its endpoint
(G2b), and that endpoint is the target. -/
theorem T8_endpoint_preserved :
    RelEq (updateFold trivM d2 topRel (compress trivM d2 topRel raw4))
        (updateFold trivM d2 topRel raw4) ∧
    RelEq (updateFold trivM d2 topRel raw4) (bI trivM d2) :=
  ⟨compress_preserves_endpoint trivM d2 raw4 topRel,
   updateFold_complete_eq_bI trivM d2 (fun i =>
     match i with
     | true => List.mem_cons_self ..
     | false =>
       List.mem_cons_of_mem _ (List.mem_cons_of_mem _
         (List.mem_cons_self ..)))⟩

/-- **T9.** Repeats contribute zero strict moves: the general laws (G2e,
G2f) at this carrier, and the T8 computation shows them biting (`raw4`
loses exactly its two repeats). -/
theorem T9_repeats_contribute_nothing :
    (∀ (E : Fin 3 → Fin 3 → Prop) (i : Bool),
      ¬ strictAt trivM d2 (witnessUpdate trivM (d2 i) E) i) ∧
    (∀ (E : Fin 3 → Fin 3 → Prop) (i : Bool) (l : List Bool),
      compress trivM d2 E (i :: i :: l) = compress trivM d2 E (i :: l)) ∧
    (compress trivM d2 topRel raw4).length + 2 = raw4.length :=
  ⟨fun E i => repeat_not_strict trivM d2 E i,
   fun E i l => compress_cons_cons_repeat trivM d2 E i l,
   by rw [T8_compress_raw4]; rfl⟩

/-! ## T10 — empty and constant families: terminal, not faithful -/

/-- The empty probe family (`I := Empty`). -/
def dEmpty : (i : Empty) → Fin 3 → Bool := fun i => i.elim

/-- **T10 (empty).** With NO admitted probes every observer is saturated
(terminality is vacuous), the target is `⊤` — and the terminal observer is
NOT faithful: it relates the distinct states `0` and `1`. -/
theorem T10_empty_terminal_nonfaithful :
    (∀ E : Fin 3 → Fin 3 → Prop, Saturated trivM dEmpty E) ∧
    RelEq (bI trivM dEmpty) (topRel : Fin 3 → Fin 3 → Prop) ∧
    (bI trivM dEmpty 0 1 ∧ (0 : Fin 3) ≠ 1) :=
  ⟨fun _ i => i.elim,
   fun _ _ => ⟨fun _ => True.intro, fun _ i => i.elim⟩,
   fun i => i.elim, by decide⟩

/-- The constant probe family. -/
def dConst : Unit → Fin 3 → Unit := fun _ _ => ()

/-- **T10 (constant).** A probe that never varies saturates the total
observer — terminal relative to its universe, faithful nowhere: what
matters is that admitted probes DIFFER somewhere, not that they exist. -/
theorem T10_const_terminal_nonfaithful :
    Saturated trivM dConst (topRel : Fin 3 → Fin 3 → Prop) ∧
    RelEq (bI trivM dConst) (topRel : Fin 3 → Fin 3 → Prop) ∧
    (bI trivM dConst 0 1 ∧ (0 : Fin 3) ≠ 1) :=
  ⟨fun _ x y =>
     ⟨fun _ => True.intro, fun _ _ => ⟨True.intro, rfl⟩⟩,
   fun _ _ => ⟨fun _ => True.intro, fun _ _ _ => rfl⟩,
   fun _ _ => rfl, by decide⟩

/-! ## T11 — jointly separating probes terminate at equality -/

/-- **T11.** On the jointly separating family `d2`, EVERY saturated observer
above the target is the diagonal: complete universes terminate faithfully. -/
theorem T11_separating_terminates_at_equality :
    ∀ E : Fin 3 → Fin 3 → Prop, Sub (bI trivM d2) E →
      Saturated trivM d2 E → RelEq E diag3 :=
  fun _ hBE hsat =>
    separating_saturated_eq_diagonal trivM d2 d2_separating hBE hsat

/-! ## T12 — same outcome type, same named pair, different relative targets -/

/-- `E1` is saturated for the `pi1` universe (its own relative target)… -/
theorem T12_E1_saturated_own : Saturated trivM typedFamily E1 := by
  intro _ x y
  constructor
  · intro h
    exact (h ()).1
  · intro h
    exact fun _ => ⟨h, h⟩

/-- …but NOT for the `pi2` universe: `pi2` drops `(0, 2)` from `E1`. -/
theorem T12_E1_not_saturated_other :
    ¬ Saturated trivM NGg.typedFamily2 E1 := by
  intro hsat
  have h : witnessUpdate trivM (NGg.typedFamily2 ()) E1 0 2 :=
    (hsat () 0 2).mpr (by decide)
  exact absurd (h ()).2 (by decide)

/-- **T12 (E2 face — round-1 repair).** The mirror-image of the two facts
above. Round 1 mechanized only the `E1` half and let the ledger narrow the
frozen "each `E_k`" wording; symmetry is an argument, not a proof, so the
`E2` faces are now proved too. -/
theorem T12_E2_saturated_own : Saturated trivM NGg.typedFamily2 E2 := by
  intro _ x y
  constructor
  · intro h
    exact (h ()).1
  · intro h
    exact fun _ => ⟨h, h⟩

theorem T12_E2_not_saturated_other :
    ¬ Saturated trivM typedFamily E2 := by
  intro hsat
  have h : witnessUpdate trivM (typedFamily ()) E2 1 2 :=
    (hsat () 1 2).mpr (by decide)
  exact absurd (h ()).2 (by decide)

/-- **T12.** `pi1` and `pi2` have the same outcome type `Bool` and separate
the same named pair `(0, 1)`, yet the relative targets they induce are NOT
relation-equivalent — and each is terminal only for its own universe.
(Targets differ: WGOC NGg, cited; terminality facts: fresh here.) -/
theorem T12_relative_targets_differ :
    ¬ RelEq (bI trivM typedFamily) (bI trivM NGg.typedFamily2) := by
  intro h
  apply E1_ne_E2
  exact RelEq.trans' (RelEq.symm' typed_bI_eq_E1)
    (RelEq.trans' h NGg.typed2_bI_eq_E2)

/-- **T12 (Galois face).** In the two-probe universe, restricting to the
subfamily `{pi1}` gives a RELATIVE terminal at `ker pi1`: saturated on the
subfamily, equal to its relative target, NOT faithful, and NOT saturated
absolutely. An incomplete universe terminates at a nonfaithful observer. -/
theorem T12_incomplete_universe_terminates_nonfaithful :
    SaturatedOn trivM d2 (fun b => b = true) (kerF pi1) ∧
    RelEq (kerF pi1) (bS trivM d2 (fun b => b = true)) ∧
    ¬ RelEq (kerF pi1) diag3 ∧
    ¬ Saturated trivM d2 (kerF pi1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi x y
    subst hi
    constructor
    · intro h
      exact (h ()).1
    · intro h
      exact fun _ => ⟨h, h⟩
  · intro x y
    constructor
    · intro h i hi c
      subst hi
      exact h
    · intro h
      exact h true rfl ()
  · intro h
    exact absurd ((h 0 2).mp (by decide)) (by decide)
  · intro hsat
    have h : witnessUpdate trivM (d2 false) (kerF pi1) 0 2 :=
      (hsat false 0 2).mpr (by decide)
    exact absurd (h ()).2 (by decide)

/-- **T12 (no-op law, negative direction).** `pi2` is NOT in the closure of
`{pi1}`, so adding it is NOT a no-op — the boxed G4h iff, exercised on the
side that can fail. -/
theorem T12_adding_pi2_not_noop :
    ¬ cl trivM d2 (fun b => b = true) false ∧
    ¬ RelEq (bS trivM d2 (insertP false (fun b => b = true)))
        (bS trivM d2 (fun b => b = true)) := by
  have hnotcl : ¬ cl trivM d2 (fun b => b = true) false := by
    intro hcl
    have hb : bS trivM d2 (fun b => b = true) 0 2 := by
      intro i hi c
      subst hi
      rfl
    exact absurd (hcl 0 2 hb ()) (by decide)
  exact ⟨hnotcl,
    fun h => hnotcl ((adding_probe_is_noop trivM d2 (fun b => b = true)
      false).mp h)⟩

/-! ## T13 — selectors cannot leave the admitted universe -/

/-- **T13.** The selector is TYPED into the admitted index set — an
unadmitted probe is unrepresentable, not merely forbidden — and the
mechanized consequence: no stage of ANY adaptive run, under ANY selector,
ever cuts below `B_I`. Unadmitted distinctions cannot enter the loop. -/
theorem T13_no_run_below_target :
    ∀ (σ : (Fin 3 → Fin 3 → Prop) → Bool) (E₀ : Fin 3 → Fin 3 → Prop),
      Sub (bI trivM d2) E₀ →
      ∀ n, Sub (bI trivM d2) (adaptRun trivM d2 σ E₀ n) :=
  fun σ E₀ hBE n => adaptRun_bI_lower trivM d2 σ E₀ hBE n

/-! ## T14 — "no witness found" must not imply saturation -/

/-- A witness searcher: may return a candidate probe, or give up. -/
def Searcher (X' I' : Type) : Type := (X' → X' → Prop) → Option I'

/-- The searcher that always times out. -/
def constNone : Searcher (Fin 3) Unit := fun _ => none

/-- **T14.** The always-timeout searcher returns `none` on an observer that
is provably NOT saturated: `⊤` under the `pi1` family still has a strict
residual. `none` is absence of a certificate, not a certificate of
absence. -/
theorem T14_none_does_not_certify_saturation :
    constNone (topRel : Fin 3 → Fin 3 → Prop) = none ∧
    ¬ Saturated trivM typedFamily (topRel : Fin 3 → Fin 3 → Prop) :=
  ⟨rfl,
   fun hsat =>
     absurd ((hsat () 0 1).mpr True.intro)
       (fun h => absurd (h ()).2 (by decide))⟩

/-- **T14 (the refuted implication).** `searcher E = none → Saturated E` is
FALSE — mechanized so no downstream loop can quietly assume it. -/
theorem T14_refuted :
    ¬ (∀ E : Fin 3 → Fin 3 → Prop,
        constNone E = none → Saturated trivM typedFamily E) :=
  fun h => T14_none_does_not_certify_saturation.2 (h topRel rfl)

/-! ## T15 — the mutation gate

Each mutation is stated as the UNIVERSAL claim the mutated definition would
make, and refuted. A gate that cannot fail is a defect; each of these fails
in exactly one place if the corresponding definition is correct. -/

/-- **T15a (reverse `Sub`).** Mutate G1c's hypothesis to `Sub E (bI M d)`.
Refuted: under the non-separating `pi1`-only family, the diagonal is BELOW
the target, saturated, and yet not the target. The lower bound
`Sub (bI M d) E` is load-bearing and cannot be reversed. -/
theorem T15a_reversed_sub_mutation_fails :
    ¬ (∀ E : Fin 3 → Fin 3 → Prop, Sub E (bI trivM typedFamily) →
        (Saturated trivM typedFamily E ↔
          RelEq E (bI trivM typedFamily))) := by
  intro hmut
  have hsub : Sub diag3 (bI trivM typedFamily) := by
    intro x y h
    rw [h]
    exact fun _ _ => rfl
  have hsat : Saturated trivM typedFamily diag3 := by
    intro _ x y
    constructor
    · intro h
      exact (h ()).1
    · intro h
      subst h
      exact fun _ => ⟨rfl, rfl⟩
  have hEq := (hmut diag3 hsub).mp hsat
  have h02 : diag3 0 2 :=
    (hEq 0 2).mpr ((typed_bI_eq_E1 0 2).mpr (by decide))
  exact absurd h02 (by decide)

/-- **T15b (drop context quantification).** Mutate the update to
`E ∩ ker p` (no contextual core). Refuted on the Amp3 carrier: `eNow` is a
fixed point of every context-free update, sits above the target, and is NOT
the target — the difference lives one context word away, exactly where the
mutation stopped looking. -/
theorem T15b_context_free_mutation_fails :
    ¬ (∀ E : Fin 3 → Fin 3 → Prop, Sub (bI Amp3.M Amp3.probe) E →
        ((∀ i : Unit, RelEq (interRel E (kerF (Amp3.probe i))) E) ↔
          RelEq E (bI Amp3.M Amp3.probe))) := by
  intro hmut
  have hcf : ∀ i : Unit,
      RelEq (interRel eNow (kerF (Amp3.probe i))) eNow :=
    fun _ x y => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hEq := (hmut eNow eNow_contains_bI).mp hcf
  exact Amp3.differ_later ((((hEq 1 2).mp rfl)) () [()])

/-- **T15c (count no-ops as strict).** Mutate G2i by replacing the strict
count with the RAW run length. Refuted: a redundant length-4 run over
`|X| = 3` violates the mutated bound… -/
theorem T15c_raw_length_mutation_fails :
    ¬ (∀ l : List Unit,
        l.length + (reps (topRel : Fin 3 → Fin 3 → Prop) xs).length ≤
          xs.length) := by
  intro hmut
  exact absurd (hmut [(), (), (), ()]) (by decide)

/-- …while the INTRINSIC strict count of that very run obeys the budget, and
the run is a complete legal fold reaching the target. Counting a no-op as a
strict move is the exact mutation the compression operator exists to
refuse. -/
theorem T15c_strict_count_obeys :
    (compress trivM typedFamily topRel [(), (), (), ()]).length +
        (reps (topRel : Fin 3 → Fin 3 → Prop) xs).length ≤ xs.length ∧
    RelEq (updateFold trivM typedFamily topRel [(), (), (), ()])
      (bI trivM typedFamily) :=
  ⟨fold_compressed_run_bound trivM typedFamily xs xs_complete
      [(), (), (), ()] topRel topRel_equivalence,
   updateFold_complete_eq_bI trivM typedFamily
     (fun i => match i with | () => List.mem_cons_self ..)⟩

/-- All Boolean-valued probes jointly: the mutated "universe". -/
def bAll : Fin 3 → Fin 3 → Prop :=
  fun x y => ∀ f : Fin 3 → Bool, f x = f y

/-- Quantifying over ALL functions collapses the target to the diagonal —
the mutation erases the declared universe entirely. -/
theorem bAll_eq_diag : RelEq bAll diag3 := by
  intro x y
  constructor
  · intro h
    have h1 := h (fun z => decide (z = x))
    have h2 : decide (y = x) = true := by
      rw [← h1]
      exact decide_eq_true rfl
    exact (of_decide_eq_true h2).symm
  · intro h
    subst h
    exact fun _ => rfl

/-- **T15d (quantify over all functions).** Mutate the target from the
DECLARED universe's `bI` to `bAll`. Refuted: `E1` is saturated for its
declared universe and equal to ITS target, but not to the mutated one — a
learning law quantified over undeclared probes is false. This is the
Genesis-Bias fence in learning form: there is no view from nowhere, only
declared probe families. -/
theorem T15d_all_functions_mutation_fails :
    ¬ (∀ E : Fin 3 → Fin 3 → Prop, Sub bAll E →
        (Saturated trivM typedFamily E ↔ RelEq E bAll)) := by
  intro hmut
  have hsub : Sub bAll E1 := by
    intro x y h
    have hxy : x = y := (bAll_eq_diag x y).mp h
    rw [hxy]
    rfl
  have hEq := (hmut E1 hsub).mp T12_E1_saturated_own
  have h02 : bAll 0 2 := (hEq 0 2).mp (by decide)
  exact absurd ((bAll_eq_diag 0 2).mp h02) (by decide)

end Tests

end CGOC
