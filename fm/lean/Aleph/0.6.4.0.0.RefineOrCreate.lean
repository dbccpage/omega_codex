/-
  RefineOrCreate — Discovery/Cogops piece 1 foundational slice.

  Source: atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/
          248_two_reports_one_demand (manuscript 248, "Two Reports, One Demand"),
          resting on 241 (disjoint supports, equal full marginals) and
          243 (diagnosis iff capability constant on report fibres),
          as cited inside 248 §5.  Bodies of 241/243 were NOT fetched in
          piece 1 (GitHub 429 fence); only 248's own statements are used.

  Canonical owners recovered first (statement level, blob-SHA-matched to
  main cf80c893; see OWNER_RECOVERY.md):
    * `Aleph.Obstruction.O pi need a b := pi a = pi b ∧ need a ≠ need b`
      and `Factors`, `O_blocks_factors`  (0.0.0.0.4.FiberObstruction)
    * `Aleph.Refinement.Joint`, `joint_adequate`, `joint_least`
      (least *distinguishing*, no cost priced)  (0.0.0.0.5.Refinement)
    * post-processing cannot remove the obstruction
      (0.0.0.0.6.TeachingInterface, 0.2.1.0.0.Collision)
  So the two-reports core itself is already owned and is NOT rebuilt here.
  The residue built here is the part no recovered owner states, in two
  layers that must not be conflated (PR #1275 review remediation):
  (i) an *adequacy dichotomy* — any adequate response, on the same
  carrier or after a carrier map, separates the pair in the new report
  or identifies its demands in the new demand; this is a disjunctive
  consequence of adequacy alone (the obstruction hypothesis is unused
  in its proof) and is NOT by itself the operational two-rule
  calculus of 248 §1; (ii) an *operational transition classification*
  relative to the original obstructed pair — separation-only /
  identification-only / both / neither (obstruction persists) — where
  the obstruction hypothesis is what makes each disjunct a genuine
  change (was identified, now separated; was different, now
  identified), plus retention corollaries and carrier-map erasure.
  No cost functional is admitted in this file: "price" language from
  piece 1 is replaced by structural necessities; quantitative prices
  live in piece 2 (`PricedRefinement.lean`) under an explicitly
  stated cost functional + comparison class.  This file does not
  identify with any canonical two-rule calculus or S^n promotion;
  it is Discovery-local pending review.

  Promotion pass: `Obstructed` / `Factors` are now abbrevs of the
  owner shapes `Aleph.Obstruction.O` / `Aleph.Obstruction.Factors`
  (imported below; bodies verified identical, defeq at Type 0).
  `Adequate` remains local: no Obstruction/Refinement owner; body
  equals `InstitutionRecovery.FiberConstant`, aliasing fenced in
  PLACEMENT_MAP.md. No Mathlib.

  AuthorityEffect: None.  No sorry / admit / axioms beyond Lean core;
  every declaration is audited with `#print axioms` at the end.
-/

import Aleph.«0.0.0.0.4.FiberObstruction»

namespace Aleph.Discovery.Cogops

/-- Owner shape `Aleph.Obstruction.O`: two reports equal, demand differs. -/
abbrev Obstructed {S R Q : Type} (report : S → R) (demand : S → Q) (x y : S) : Prop :=
  Aleph.Obstruction.O report demand x y

/-- Owner shape `Aleph.Obstruction.Factors`: demand decodes from report. -/
abbrev Factors {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  Aleph.Obstruction.Factors report demand

/-- A report is adequate for a demand when the demand is constant on
    report fibres.  This is the fibre form owned, in realized-fibre and
    finite variants, by `Aleph.Obstruction` / `QuotientDescent` /
    `RetentionAndRefusal`; stated here as the response predicate. -/
def Adequate {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  ∀ x y, report x = report y → demand x = demand y

/-- Owner `Aleph.Obstruction.O_blocks_factors`, implicit-binder wrapper
    (one direction; the naive converse is false — empty answer type —
    see OWNER_RECOVERY.md gap G1). -/
theorem obstructed_blocks_factors {S R Q : Type} {report : S → R} {demand : S → Q}
    {x y : S} (h : Obstructed report demand x y) : ¬ Factors report demand :=
  Aleph.Obstruction.O_blocks_factors report demand h

/-- Adequacy is exactly the absence of an obstructed pair.  (The
    decoder-existence iff is the owners' realized-fibre theorem; this
    fibre form needs no choice and no inhabitedness hypothesis.) -/
theorem adequate_iff_no_obstructed {S R Q : Type} [DecidableEq Q]
    {report : S → R} {demand : S → Q} :
    Adequate report demand ↔ ∀ x y, ¬ Obstructed report demand x y := by
  constructor
  · intro h x y hxy
    exact hxy.2 (h x y hxy.1)
  · intro h x y hxy
    by_cases hd : demand x = demand y
    · exact hd
    · exact absurd ⟨hxy, hd⟩ (h x y)

/-! ## Adequacy dichotomy (disjunctive; not the operational calculus) -/

/-- **Adequacy dichotomy, same carrier.**  Let `(report, demand)` be obstructed
    at `x, y`.  Any adequate response `(report', demand')` on the same
    carrier either separates the pair in the new report (Rule 1: resolve
    — refine until the reports differ) or identifies the pair's demands
    in the new demand (Rule 2: create structure — change the world so
    the difference no longer matters, or is carried elsewhere).
    Holds on: `DecidableEq R'` as the only priced Term (finite report
    types supply it; without it only the negative form — the response
    is not obstructed at the pair — is constructive).  Arbitrary
    carrier/demand types, no finiteness or choice.  Note the proof
    does not use the obstruction hypothesis: adequacy alone forces
    the disjunction at every pair; the obstruction is what makes
    each disjunct a genuine change (separating what was identified,
    or identifying what differed).  Does not establish: that
    either move is available, admissible, or affordable — price and
    admissibility are Terms the manuscripts attach per instance
    (222/225/226 in 248 §1) and are not priced here. -/
theorem adequacy_dichotomy {S R Q R' Q' : Type} [DecidableEq R']
    {report : S → R} {demand : S → Q} {report' : S → R'} {demand' : S → Q'}
    {x y : S} (_hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand') :
    report' x ≠ report' y ∨ demand' x = demand' y := by
  by_cases hsep : report' x = report' y
  · exact Or.inr (hadeq x y hsep)
  · exact Or.inl hsep

/-- **Adequacy dichotomy, carrier map.**  Let `e : S → S'` be an
    arbitrary carrier *map* (not assumed injective — calling it an
    embedding without that hypothesis was piece-1 overclaim, fixed
    per review) with new report/demand adequate on `S'`.  For the
    obstructed pair, still either the new report separates their
    images or the new demand identifies them.  If `e` collapses the
    pair (`e x = e y`), separation is impossible and identification
    is forced: that is erasure, classified below, not successful
    structure creation.  The injective-embedding variant is separate.
    This theorem does not claim `e` is computable, authorized, or
    report-decidable — those are priced Terms. -/
theorem adequacy_dichotomy_carrier_map {S S' R Q R' Q' : Type} [DecidableEq R']
    {report : S → R} {demand : S → Q}
    (e : S → S') {report' : S' → R'} {demand' : S' → Q'}
    {x y : S} (_hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand') :
    report' (e x) ≠ report' (e y) ∨ demand' (e x) = demand' (e y) := by
  by_cases hsep : report' (e x) = report' (e y)
  · exact Or.inr (hadeq (e x) (e y) hsep)
  · exact Or.inl hsep

/-- Boundary check on the dichotomy's strength: separating the named
    pair (or identifying its demands) does NOT by itself give adequacy
    — a third element can carry a fresh obstruction.  So `adequacy_dichotomy`
    is a necessary condition on responses, not a sufficient recipe.
    Refused near-miss, by `decide` on `Fin 3`. -/
theorem separation_at_pair_not_adequate :
    ∃ (report' : Fin 3 → Bool) (demand' : Fin 3 → Fin 3),
      report' 0 ≠ report' 1 ∧ ¬ Adequate report' demand' := by
  refine ⟨fun i => decide (i = 0), id, by decide, ?_⟩
  intro h
  have := h 1 2 (by decide)
  exact (by decide : ¬ ((1 : Fin 3) = 2)) this

/-! ## Constructions exist; structural necessities (no cost functional) -/

/-- Rule 1 always exists at the level of functions: refine by pairing
    the report with the demand.  This is `Aleph.Refinement.Joint` /
    `joint_adequate`, restated; `joint_least` (least distinguishing)
    is the owner's, not reproved.  Price/admissibility fence: this
    refinement consults the demand itself, which an institution may
    not be able or allowed to do — that constraint is a Term
    (OWNER_RECOVERY.md gap G3), not discharged here. -/
theorem resolve_joint {S R Q : Type} (report : S → R) (demand : S → Q) :
    Adequate (fun x => (report x, demand x)) demand := by
  intro x y h
  exact congrArg Prod.snd h

/-- The joint refinement refines the original report (equal refined
    reports ⇒ equal original reports): Rule 1 only adds distinctions. -/
theorem resolve_joint_refines {S R Q : Type} (report : S → R) (demand : S → Q)
    {x y : S} (h : (report x, demand x) = (report y, demand y)) :
    report x = report y :=
  congrArg Prod.fst h

/-- Rule 2 always exists at the level of functions: replace the demand
    by a constant one (the difference no longer matters).  The structural
    consequence is total demand collapse, made exact by
    `report_unchanged_forces_collapse` below; whether the collapsed
    demand is acceptable is an institutional Term, not a theorem. -/
theorem create_constant_demand {S R Q : Type} (report : S → R) (q : Q) :
    Adequate report (fun _ => q) := by
  intro x y _
  rfl

/-- **Structural necessity: report unchanged.**  If the report is
    kept and the response is adequate, the new demand identifies the
    obstructed pair, whose old demands differed.  No cost functional
    is admitted here, so this is not a quantitative price claim. -/
theorem report_unchanged_forces_collapse {S R Q Q' : Type}
    {report : S → R} {demand : S → Q} {demand' : S → Q'} {x y : S}
    (hobs : Obstructed report demand x y)
    (hadeq : Adequate report demand') :
    demand' x = demand' y ∧ demand x ≠ demand y :=
  ⟨hadeq x y hobs.1, hobs.2⟩

/-- **Structural necessity: demand unchanged.**  If the demand is
    kept and the response is adequate, the new report must separate
    the obstructed pair: resolution cannot be faked by relabelling. -/
theorem demand_unchanged_forces_separation {S R Q R' : Type}
    {report : S → R} {demand : S → Q} {report' : S → R'} {x y : S}
    (hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand) :
    report' x ≠ report' y := by
  intro hsep
  exact hobs.2 (hadeq x y hsep)

/-- Post-processing cannot resolve: composing the report with any
    function `g` (re-encoding, hashing, renaming the container) keeps
    the obstruction.  Restates the owners'
    `Teaching.postprocess_keeps_obstruction` /
    `Collision.removal_needs_structure` in adequacy form. -/
theorem postprocess_cannot_resolve {S R Q R' : Type}
    {report : S → R} {demand : S → Q} (g : R → R') {x y : S}
    (hobs : Obstructed report demand x y) :
    ¬ Adequate (g ∘ report) demand := by
  intro hadeq
  exact hobs.2 (hadeq x y (by simp [Function.comp, hobs.1]))

/-! ## Boundaries: degenerate carriers carry no obstruction -/

/-- No element obstructs itself. -/
theorem not_obstructed_self {S R Q : Type} (report : S → R) (demand : S → Q)
    (x : S) : ¬ Obstructed report demand x x :=
  fun h => h.2 rfl

/-- On a subsingleton carrier there is no obstructed pair: the
    obstruction needs two inputs the world treats differently.
    (Singleton/empty boundary, checked before any bridge claim.) -/
theorem no_obstruction_subsingleton {S R Q : Type} [Subsingleton S]
    (report : S → R) (demand : S → Q) (x y : S) :
    ¬ Obstructed report demand x y := by
  intro h
  exact h.2 (by rw [Subsingleton.elim x y])

/-! ## The 248 §2 / 241 witness, finite form

    Carrier: the two supports `x = {00, 11}`, `y = {01, 10}`, encoded as
    `Bool` (`false` = x, `true` = y).  Report: the pair of full
    coordinate marginals, both `{0,1} × {0,1}` — encoded as the constant
    `(true, true)` ("both values present in each coordinate"); the
    marginal computation itself is recomputed exactly in
    `controls_refine_or_create.py`.  Demand: the support itself,
    encoded by the identity.  One Boolean parity coordinate
    (`parity x = 0`, `parity y = 1`) separates them; quantitative
    minimality is stated only against the constant-report comparison
    class below. -/

/-- Witness report: equal full marginals for both supports. -/
def witnessReport : Bool → Bool × Bool := fun _ => (true, true)

/-- Witness demand: the support, distinguishing x from y. -/
def witnessDemand : Bool → Bool := id

/-- The witness is obstructed: reports equal, demands differ. -/
theorem witness_obstructed :
    Obstructed witnessReport witnessDemand false true :=
  ⟨rfl, by decide⟩

/-- Positive detection: the unchanged witness is not adequate, and no
    decoder exists.  (A checker that cannot fire here proves nothing.) -/
theorem witness_not_adequate : ¬ Adequate witnessReport witnessDemand := by
  intro h
  exact (by decide : ¬ (false = true)) (h false true rfl)

theorem witness_no_decoder : ¬ Factors witnessReport witnessDemand :=
  obstructed_blocks_factors witness_obstructed

/-- Rule 1 on the witness: add the parity bit; adequate, and the pair
    is separated.  One Boolean coordinate suffices (248 §2); the
    matching lower bound is only against constant reports
    (`witness_constant_report_not_adequate`), not a general
    one-bit optimality claim. -/
theorem witness_resolve_parity :
    Adequate (fun b => (witnessReport b, b)) witnessDemand ∧
    (witnessReport false, false) ≠ (witnessReport true, true) :=
  ⟨resolve_joint witnessReport witnessDemand, by decide⟩

/-- Rule 2 on the witness: constant demand is adequate but collapses
    the two supports' demands — the refused near-miss showing the
    collapse is real, not notational. -/
theorem witness_create_collapses :
    Adequate witnessReport (fun _ => false) ∧
    witnessDemand false ≠ witnessDemand true :=
  ⟨create_constant_demand witnessReport false, by decide⟩

/-- Post-processing the witness report (any relabelling of the
    marginals) cannot resolve it. -/
theorem witness_postprocess_fails (g : Bool × Bool → Bool) :
    ¬ Adequate (g ∘ witnessReport) witnessDemand :=
  postprocess_cannot_resolve g witness_obstructed

/-! ## Operational transition classification (review remediation P1a/P1b)

    Relative to the original obstructed pair `(x, y)` — originally
    identified by the report, distinguished by the demand — a response
    `(report', demand')` is separation-only, identification-only,
    both, or neither.  "Neither" is obstruction persistence at the
    pair.  Adequacy excludes neither; the obstruction hypothesis is
    what makes separation/identification genuine changes rather than
    restatements.  Retention connects the layers: a response that
    retains the demand distinction must separate; a response that
    retains the report identification must identify (collapse).
    This is a classification of transitions at one pair, not a
    canonical two-rule calculus and not an S^n promotion. -/

/-- The four operational response classes at a named pair. -/
inductive ResponseClass where
  | separationOnly
  | identificationOnly
  | both
  | neither
  deriving DecidableEq, Repr

/-- Classify a response at the pair by (separates?, identifies?). -/
def classify {S R' Q' : Type} [DecidableEq R'] [DecidableEq Q']
    (report' : S → R') (demand' : S → Q') (x y : S) : ResponseClass :=
  if report' x ≠ report' y then
    if demand' x = demand' y then ResponseClass.both
    else ResponseClass.separationOnly
  else
    if demand' x = demand' y then ResponseClass.identificationOnly
    else ResponseClass.neither

/-- **Adequate responses exclude neither, and each surviving class is
    a genuine change.**  Given the original obstruction
    (`report x = report y`, `demand x ≠ demand y`) and an adequate
    response, the classification is separation-only,
    identification-only, or both; separation reverses the original
    report identification and identification reverses the original
    demand distinction.  Holds on `DecidableEq` for the response
    types (classification is a decision); the underlying disjunction
    needs only `DecidableEq R'` (`adequacy_dichotomy`).  Does not
    establish that any class is available, admissible, or affordable
    — operation, adequacy, retention, price, and admission are
    separate layers (see PLACEMENT_MAP.md). -/
theorem adequate_response_classification {S R Q R' Q' : Type}
    [DecidableEq R'] [DecidableEq Q']
    {report : S → R} {demand : S → Q} {report' : S → R'} {demand' : S → Q'}
    {x y : S} (hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand') :
    classify report' demand' x y ≠ ResponseClass.neither ∧
    (report' x ≠ report' y → report x = report y) ∧
    (demand' x = demand' y → demand x ≠ demand y) := by
  refine ⟨?_, fun _ => hobs.1, fun _ => hobs.2⟩
  by_cases hsep : report' x ≠ report' y
  · by_cases hident : demand' x = demand' y <;> simp [classify, hsep, hident]
  · have hrep : report' x = report' y := by
      by_cases h2 : report' x = report' y
      · exact h2
      · exact absurd h2 hsep
    have hident : demand' x = demand' y := hadeq x y hrep
    simp [classify, hsep, hident]

/-- Neither = obstruction persistence at the pair: a response that
    neither separates nor identifies leaves the pair obstructed in
    the new report/demand.  Positive detection for the classifier. -/
theorem neither_is_persistence {S R' Q' : Type}
    [DecidableEq R'] [DecidableEq Q']
    {report' : S → R'} {demand' : S → Q'} {x y : S}
    (h : classify report' demand' x y = ResponseClass.neither) :
    Obstructed report' demand' x y := by
  by_cases hsep : report' x ≠ report' y
  · by_cases hident : demand' x = demand' y <;> simp [classify, hsep, hident] at h
  · by_cases hident : demand' x = demand' y
    · simp [classify, hsep, hident] at h
    · have hrep : report' x = report' y := by
        by_cases h2 : report' x = report' y
        · exact h2
        · exact absurd h2 hsep
      exact ⟨hrep, hident⟩

/-- Retention forces separation: an adequate response that retains
    the demand distinction at the pair must separate the pair in the
    new report.  (Retention layer; no price/admission content.) -/
theorem retention_forces_separation {S R' Q' : Type}
    {report' : S → R'} {demand' : S → Q'} {x y : S}
    (hadeq : Adequate report' demand') (hretain : demand' x ≠ demand' y) :
    report' x ≠ report' y :=
  fun hsep => hretain (hadeq x y hsep)

/-- Report-retention forces identification: an adequate response
    that keeps the pair identified in the report must identify its
    demands (collapse at the pair). -/
theorem report_retention_forces_identification {S R' Q' : Type}
    {report' : S → R'} {demand' : S → Q'} {x y : S}
    (hadeq : Adequate report' demand') (hkeep : report' x = report' y) :
    demand' x = demand' y :=
  hadeq x y hkeep

/-- An obstructed pair consists of distinct inputs. -/
theorem obstructed_ne {S R Q : Type} {report : S → R} {demand : S → Q}
    {x y : S} (hobs : Obstructed report demand x y) : x ≠ y :=
  fun h => hobs.2 (by rw [h])

/-- **Carrier-map erasure.**  If a carrier map collapses the
    obstructed pair (`e x = e y`), then every adequate response on
    the new carrier identifies the pair's demands at the collapsed
    point, and no response can both be adequate and retain the
    original demand distinction through `e`.  Non-injective carrier
    change at the pair is erasure/identification, not successful
    structure creation. -/
theorem carrier_map_erasure {S S' R Q R' Q' : Type}
    {report : S → R} {demand : S → Q} (e : S → S')
    {report' : S' → R'} {demand' : S' → Q'} {x y : S}
    (_hobs : Obstructed report demand x y) (hcollapse : e x = e y)
    (_hadeq : Adequate report' demand') :
    demand' (e x) = demand' (e y) ∧
    ¬ demand' (e x) ≠ demand' (e y) := by
  have h1 : demand' (e x) = demand' (e y) := by rw [hcollapse]
  exact ⟨h1, fun hne => hne h1⟩

/-- **Injective-embedding variant.**  With `e` injective, the
    obstructed pair's images remain distinct, so separation at the
    images is not ruled out by the carrier map itself; the adequacy
    dichotomy then applies as stated.  Injectivity is the priced
    hypothesis that earns the word "embedding". -/
theorem adequacy_dichotomy_carrier_embedding {S S' R Q R' Q' : Type}
    [DecidableEq R']
    {report : S → R} {demand : S → Q} (e : S → S')
    (hinj : Function.Injective e)
    {report' : S' → R'} {demand' : S' → Q'} {x y : S}
    (hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand') :
    e x ≠ e y ∧
    (report' (e x) ≠ report' (e y) ∨ demand' (e x) = demand' (e y)) :=
  ⟨fun h => obstructed_ne hobs (hinj h),
   adequacy_dichotomy_carrier_map e hobs hadeq⟩

/-- Lower bound in the stated comparison class only: no constant
    report is adequate for the witness demand.  Together with
    `witness_resolve_parity` (one Boolean coordinate suffices) this
    is the exact quantitative content; no general one-bit optimality
    over arbitrary report types is claimed. -/
theorem witness_constant_report_not_adequate (c : Bool × Bool) :
    ¬ Adequate (fun _ => c) witnessDemand := by
  intro h
  exact (by decide : ¬ (false = true)) (h false true rfl)


end Aleph.Discovery.Cogops

-- Axioms audit: every declaration above must depend on no axioms
-- beyond Lean core (expected: none at all, `propext` at most;
-- `Classical.choice` would be reported here and is not used).
#print axioms Aleph.Discovery.Cogops.obstructed_blocks_factors
#print axioms Aleph.Discovery.Cogops.adequate_iff_no_obstructed
#print axioms Aleph.Discovery.Cogops.adequacy_dichotomy
#print axioms Aleph.Discovery.Cogops.adequacy_dichotomy_carrier_map
#print axioms Aleph.Discovery.Cogops.separation_at_pair_not_adequate
#print axioms Aleph.Discovery.Cogops.resolve_joint
#print axioms Aleph.Discovery.Cogops.resolve_joint_refines
#print axioms Aleph.Discovery.Cogops.create_constant_demand
#print axioms Aleph.Discovery.Cogops.report_unchanged_forces_collapse
#print axioms Aleph.Discovery.Cogops.demand_unchanged_forces_separation
#print axioms Aleph.Discovery.Cogops.postprocess_cannot_resolve
#print axioms Aleph.Discovery.Cogops.not_obstructed_self
#print axioms Aleph.Discovery.Cogops.no_obstruction_subsingleton
#print axioms Aleph.Discovery.Cogops.witness_obstructed
#print axioms Aleph.Discovery.Cogops.witness_not_adequate
#print axioms Aleph.Discovery.Cogops.witness_no_decoder
#print axioms Aleph.Discovery.Cogops.witness_resolve_parity
#print axioms Aleph.Discovery.Cogops.witness_create_collapses
#print axioms Aleph.Discovery.Cogops.witness_postprocess_fails
#print axioms Aleph.Discovery.Cogops.adequate_response_classification
#print axioms Aleph.Discovery.Cogops.neither_is_persistence
#print axioms Aleph.Discovery.Cogops.retention_forces_separation
#print axioms Aleph.Discovery.Cogops.report_retention_forces_identification
#print axioms Aleph.Discovery.Cogops.obstructed_ne
#print axioms Aleph.Discovery.Cogops.carrier_map_erasure
#print axioms Aleph.Discovery.Cogops.adequacy_dichotomy_carrier_embedding
#print axioms Aleph.Discovery.Cogops.witness_constant_report_not_adequate
