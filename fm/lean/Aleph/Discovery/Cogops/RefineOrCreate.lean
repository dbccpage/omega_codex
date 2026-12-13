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
      and `Factors`, `O_blocks_factors`  (0.0.0.0.3.Obstruction)
    * `Aleph.Refinement.Joint`, `joint_adequate`, `joint_least`
      (least *distinguishing*, no cost priced)  (0.0.0.0.4.Refinement)
    * post-processing cannot remove the obstruction
      (0.0.0.0.6.TeachingInterface, 0.2.1.0.0.Collision)
  So the two-reports core itself is already owned and is NOT rebuilt here.
  The residue built here is the part no recovered owner states:
  248 §1's "exactly two moves, there is no third" as an exhaustive,
  priced dichotomy — any adequate response, on the same carrier or after
  a carrier change, either separates the obstructed pair in the new
  report (Rule 1, resolve) or identifies its demands in the new demand
  (Rule 2, create structure / change what is demanded) — together with
  the two forced-move corollaries and the demand-collapse price of
  Rule 2 when the report is left unchanged.

  This file is Init-only and restates the owner shapes (`Obstructed`,
  `Factors`) rather than importing them, so it checks standalone under
  Lean 4.35.0 core with no Mathlib.  Restatement is a fence, not a new
  owner: on promotion these should be replaced by imports of
  `Aleph.Obstruction` / `Aleph.Refinement` (see PLACEMENT_MAP.md).

  AuthorityEffect: None.  No sorry / admit / axioms beyond Lean core;
  every declaration is audited with `#print axioms` at the end.
-/

namespace Aleph.Discovery.Cogops

/-- Restatement of `Aleph.Obstruction.O`: two reports equal, demand differs.
    Owner: `0.0.0.0.3.Obstruction`. -/
def Obstructed {S R Q : Type} (report : S → R) (demand : S → Q) (x y : S) : Prop :=
  report x = report y ∧ demand x ≠ demand y

/-- Restatement of `Aleph.Obstruction.Factors`: demand decodes from report. -/
def Factors {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (report x) = demand x

/-- A report is adequate for a demand when the demand is constant on
    report fibres.  This is the fibre form owned, in realized-fibre and
    finite variants, by `Aleph.Obstruction` / `QuotientDescent` /
    `RetentionAndRefusal`; stated here as the response predicate. -/
def Adequate {S R Q : Type} (report : S → R) (demand : S → Q) : Prop :=
  ∀ x y, report x = report y → demand x = demand y

/-- Restatement of `Aleph.Obstruction.O_blocks_factors` (one direction;
    the naive converse is false — empty answer type — see
    OWNER_RECOVERY.md gap G1). -/
theorem obstructed_blocks_factors {S R Q : Type} {report : S → R} {demand : S → Q}
    {x y : S} (h : Obstructed report demand x y) : ¬ Factors report demand := by
  rintro ⟨d, hd⟩
  exact h.2 (by rw [← hd x, ← hd y, h.1])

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

/-! ## The dichotomy (248 §1: "exactly two moves. There is no third.") -/

/-- **No third move, same carrier.**  Let `(report, demand)` be obstructed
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
theorem dichotomy {S R Q R' Q' : Type} [DecidableEq R']
    {report : S → R} {demand : S → Q} {report' : S → R'} {demand' : S → Q'}
    {x y : S} (_hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand') :
    report' x ≠ report' y ∨ demand' x = demand' y := by
  by_cases hsep : report' x = report' y
  · exact Or.inr (hadeq x y hsep)
  · exact Or.inl hsep

/-- **No third move, carrier change.**  Rule 2 in 248 also creates a new
    carrier.  Formalized: embed the old carrier by `e : S → S'` (the new
    container, jurisdiction, key, name) with new report/demand adequate
    on `S'`.  For the obstructed pair, still either the new report
    separates their images (the difference became visible — resolution
    relocated) or the new demand identifies them (the difference no
    longer matters).  The obstruction, if it persists, lives at the
    router: this theorem does not claim `e` itself is computable,
    authorized, or report-decidable — those are priced Terms. -/
theorem dichotomy_carrier {S S' R Q R' Q' : Type} [DecidableEq R']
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
    — a third element can carry a fresh obstruction.  So `dichotomy`
    is a necessary condition on responses, not a sufficient recipe.
    Refused near-miss, by `decide` on `Fin 3`. -/
theorem separation_at_pair_not_adequate :
    ∃ (report' : Fin 3 → Bool) (demand' : Fin 3 → Fin 3),
      report' 0 ≠ report' 1 ∧ ¬ Adequate report' demand' := by
  refine ⟨fun i => decide (i = 0), id, by decide, ?_⟩
  intro h
  have := h 1 2 (by decide)
  exact (by decide : ¬ ((1 : Fin 3) = 2)) this

/-! ## The two moves exist (constructions), and what each costs -/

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
    by a constant one (the difference no longer matters).  The price
    is total demand collapse, made exact by
    `report_unchanged_forces_collapse` below; whether the collapsed
    demand is acceptable is an institutional Term, not a theorem. -/
theorem create_constant_demand {S R Q : Type} (report : S → R) (q : Q) :
    Adequate report (fun _ => q) := by
  intro x y _
  rfl

/-- **Price of Rule 2 with the report unchanged.**  If the report is
    kept and the response is adequate, the new demand must identify
    every pair the old report identified — in particular the
    obstructed pair, whose old demands differed.  Structure creation
    that leaves the report alone pays by surrendering exactly those
    demand distinctions. -/
theorem report_unchanged_forces_collapse {S R Q Q' : Type}
    {report : S → R} {demand : S → Q} {demand' : S → Q'} {x y : S}
    (hobs : Obstructed report demand x y)
    (hadeq : Adequate report demand') :
    demand' x = demand' y ∧ demand x ≠ demand y :=
  ⟨hadeq x y hobs.1, hobs.2⟩

/-- **Price of Rule 1 with the demand unchanged.**  If the demand is
    kept and the response is adequate, the new report must separate
    the obstructed pair: resolution cannot be faked by relabelling. -/
theorem demand_unchanged_forces_separation {S R Q R' : Type}
    {report : S → R} {demand : S → Q} {report' : S → R'} {x y : S}
    (hobs : Obstructed report demand x y)
    (hadeq : Adequate report' demand) :
    report' x ≠ report' y := by
  intro hsep
  exact hobs.2 (hadeq x y hsep)

/-- No third move by post-processing: composing the report with any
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
    encoded by the identity.  Rule 1 price: one parity bit
    (`parity x = 0`, `parity y = 1`), here the second coordinate. -/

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
    is separated.  Price: exactly one bit (248 §2). -/
theorem witness_resolve_parity :
    Adequate (fun b => (witnessReport b, b)) witnessDemand ∧
    (witnessReport false, false) ≠ (witnessReport true, true) :=
  ⟨resolve_joint witnessReport witnessDemand, by decide⟩

/-- Rule 2 on the witness: constant demand is adequate but collapses
    the two supports' demands — the refused near-miss showing the
    price is real, not notational. -/
theorem witness_create_collapses :
    Adequate witnessReport (fun _ => false) ∧
    witnessDemand false ≠ witnessDemand true :=
  ⟨create_constant_demand witnessReport false, by decide⟩

/-- Post-processing the witness report (any relabelling of the
    marginals) cannot resolve it. -/
theorem witness_postprocess_fails (g : Bool × Bool → Bool) :
    ¬ Adequate (g ∘ witnessReport) witnessDemand :=
  postprocess_cannot_resolve g witness_obstructed

end Aleph.Discovery.Cogops

-- Axioms audit: every declaration above must depend on no axioms
-- beyond Lean core (expected: none at all, `propext` at most;
-- `Classical.choice` would be reported here and is not used).
#print axioms Aleph.Discovery.Cogops.obstructed_blocks_factors
#print axioms Aleph.Discovery.Cogops.adequate_iff_no_obstructed
#print axioms Aleph.Discovery.Cogops.dichotomy
#print axioms Aleph.Discovery.Cogops.dichotomy_carrier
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
