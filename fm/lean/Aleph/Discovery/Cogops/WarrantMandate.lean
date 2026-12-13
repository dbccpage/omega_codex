/-
  WarrantMandate — Discovery/Cogops piece 4 (gap G4, Admission layer).

  Sources (statement-level, fetched piece 2; principal texts
  re-read piece 4):
    * 230_matching_warrant_to_mandate — overlap/readiness interval
      [max(0,a+g-N), min(a,g)] from unpaired totals; exact worst-case
      lookup price min(a,N-a) for 0<g<N (named A, reliable grant-bit
      lookups, deterministic adaptive auditor); docket prices add.
    * 242_when_benchmark_warrant_transfers — benchmark warrant
      implies external warrant for every r : α → Option α iff pair
      subsumption; anchor-cover and kernel-refining preservation.
      Manuscript declarations live in fm/lean/Math/CognitiveWarfare/
      BenchmarkWarrant.lean (supplied; not imported here).
    * 150_evaluation_authority_separation — report/finding/
      authorization gate ladder, missing-block gates, salience /
      confidence / claimed_stage decoys. Manuscript has its own
      12-theorem Lean file (supplied); §4 restates the gate shape
      only as the admission predicate's finite instance, fenced.
    * 243 (owned-duplicate fibre criterion; grant ≠ execution
      fixtures), 244 (prescribed scores vs external recovery
      fixtures), 231 (eight-case register; docket/journal lookup
      prices; rectangle criterion supplied, not built here).

  Canonical owners recovered first (OWNER_RECOVERY.md):
    * `0.0.0.0.5.AuthIncompleteness` — authorization needs adequacy,
      split fibre blocks total authorization (Bool-demand adequacy,
      one direction; name collision fenced).
    * `0.2.5.0.9.LocalContactWarrant` — local_warrant_iff fibre
      separation at two grips; no counts/prices/admission predicate.
    * `Aleph.Obstruction.O/Factors`, `Aleph.Refinement.joint_least`
      — obstruction/factorization, least distinguishing.
    * Piece 2 `PricedRefinement` — cheapest adequate, Nat-family
      minimum; admission was explicitly unpriced there. Piece 3
      `SummaryDecidesAll` — reusable summary = warrant across
      future contexts.
  No mandate calculus / admission predicate owner was recovered
  (`mandate` in Aleph is a Bool field, SourceInstitution.Admission).
  Restated shapes are a fence, not a new owner.

  What is built (the residue):
    1. Admission/optimization: cheapest admitted adequate candidate
       exists over any nonempty admitted-adequate family at Nat
       prices; cheapest adequate may be inadmissible (mandate
       restriction strictly raises the admitted price); adequate
       and admitted may both be nonempty with no admitted adequate
       candidate. Admission is a predicate supplied per instance —
       this file does not decide who may admit.
    2. 230 overlap bounds in indicator-count form + docket
       additivity + count identities behind the lookup upper bound.
       Interval attainment (every integer) and exact lookup price
       are finite-exhaustive in controls (decision-tree DP);
       adversary lower bound as stated in 230 is supplied prose —
       component-classified in the ledger, not kernel-claimed.
    3. 242 transfer is OWNED by fm/lean/Math/CognitiveWarfare/
       BenchmarkWarrant.lean (benchmark_adequate_for_all_reports_iff,
       anchored chain, kernel-refining step; statement-level diff
       piece 4) — not rebuilt. Residue built: restricted report
       families may omit the necessity witness (counterexample),
       in Bool-scope restated shapes, fenced.
    4. 150 gate ladder as admission instance + decoy invariance.
    5. 243/244/231 finite fixtures: grant ≠ execution (no decoder),
       score/recovery rows, register eligible count 3.

  Cost functionals + comparison classes (explicit):
    * §1: cost = admitted Nat price on candidates; class = stated
      candidate family + admission predicate. Cheapest claims are
      relative to both; no price/admission is operationally correct.
    * §2: cost = number of reliable grant-bit lookups; class =
      deterministic adaptive auditors, named A, fixed register.
      Kernel part is bounds/identities only; exact price is
      controls (DP, N ≤ 6) + supplied adversary argument.
  Holds on: arbitrary types; Bool scopes in §3 (decidable
  membership priced as data); DecidableEq α in necessity only.
  Does not establish: execution from eligibility, authority from
  evaluation, sampling bridges, or any institutional claim.
  AuthorityEffect: None.
-/

namespace Aleph.Discovery.Cogops.Warrant

/-! ## §1 Admission and optimization -/

/-- Cheapest admitted adequate candidate: admitted, adequate, and
    no admitted adequate candidate is strictly cheaper. Admission
    and adequacy are both supplied predicates; neither is decided
    here. -/
def CheapestAdmitted {ι : Type} (admitted adequate : ι → Prop)
    (price : ι → Nat) (i : ι) : Prop :=
  admitted i ∧ adequate i ∧
    ∀ j, admitted j → adequate j → price i ≤ price j

/-- **Admitted minimum exists.** Any nonempty admitted-adequate
    family at Nat prices has a cheapest member, any cardinality
    (well-ordering, as piece 2 COG-R2-04). Existence only;
    effective selection from an infinite family is a further Term,
    and admissibility of the minimizer is by hypothesis, not
    earned by cheapness. -/
theorem admitted_minimum_exists {ι : Type}
    {admitted adequate : ι → Prop} {price : ι → Nat}
    (hne : ∃ i, admitted i ∧ adequate i) :
    ∃ i, CheapestAdmitted admitted adequate price i := by
  obtain ⟨i₀, hi₀⟩ := hne
  have key : ∀ n i, admitted i → adequate i → price i ≤ n →
      ∃ i, CheapestAdmitted admitted adequate price i := by
    intro n
    induction n with
    | zero =>
        intro i hadm hadeq hi
        exact ⟨i, hadm, hadeq, fun _ _ _ => by omega⟩
    | succ n ih =>
        intro i hadm hadeq hi
        cases Classical.em
            (∃ j, admitted j ∧ adequate j ∧ price j < price i) with
        | inl hex =>
            obtain ⟨j, hjadm, hjadeq, hj⟩ := hex
            exact ih j hjadm hjadeq (by omega)
        | inr hno =>
            exact ⟨i, hadm, hadeq, fun j hjadm hjadeq =>
              Nat.le_of_not_gt (fun hj => hno ⟨j, hjadm, hjadeq, hj⟩)⟩
  exact key (price i₀) i₀ hi₀.1 hi₀.2 (Nat.le_refl _)

/-- **Cheapest adequate may be inadmissible.** Two adequate
    candidates, prices 0 and 1; the mandate admits only the dearer.
    The admitted minimum (1) strictly exceeds the adequate minimum
    (0): least expensive ≠ least expensive admitted, the admission
    analogue of piece 2's least-distinguishing ≠ cheapest. -/
theorem cheapest_adequate_may_be_inadmissible :
    ∃ (admitted adequate : Bool → Prop) (price : Bool → Nat),
      (∀ i, adequate i) ∧
      (∃ i, adequate i ∧ ∀ j, adequate j → price i ≤ price j ∧
        ¬ admitted i) ∧
      (∀ i, CheapestAdmitted admitted adequate price i → price i = 1) := by
  refine ⟨fun i => i = true, fun _ => True,
    fun i => if i then 1 else 0, fun _ => trivial,
    ⟨false, trivial, fun j _ => ⟨Nat.zero_le _, by simp⟩⟩, ?_⟩
  rintro i ⟨hadm, -, -⟩
  cases i with
  | false => simp at hadm
  | true => rfl

/-- **No admitted adequate candidate.** Adequate and admitted can
    both be nonempty while their intersection is empty: existence
    of an adequate response and existence of a mandate do not
    jointly give an admissible adequate response. -/
theorem no_admitted_adequate_example :
    ∃ (admitted adequate : Bool → Prop),
      (∃ i, adequate i) ∧ (∃ i, admitted i) ∧
      ¬ ∃ i, admitted i ∧ adequate i := by
  refine ⟨fun i => i = true, fun i => i = false,
    ⟨false, rfl⟩, ⟨true, rfl⟩, ?_⟩
  rintro ⟨i, h1, h2⟩
  rw [h2] at h1
  exact Bool.false_ne_true h1

/-- Budget form: an admitted adequate candidate within budget is
    exactly the feasibility question; expanding the mandate
    (pointwise weaker admission predicate) preserves feasibility.
    Direction checked: weaker admission, more candidates. -/
theorem mandate_expansion_preserves_feasibility {ι : Type}
    {admitted admitted' adequate : ι → Prop} {price : ι → Nat}
    {budget : Nat}
    (hexpand : ∀ i, admitted i → admitted' i)
    (hfeas : ∃ i, admitted i ∧ adequate i ∧ price i ≤ budget) :
    ∃ i, admitted' i ∧ adequate i ∧ price i ≤ budget := by
  obtain ⟨i, h1, h2, h3⟩ := hfeas
  exact ⟨i, hexpand i h1, h2, h3⟩

/-! ## §2 Overlap bounds (230) and the register (231)

    Indicator counts over a named case list. `A` = warrant-evidence
    bit, `G` = grant bit; readiness = both. Lists may repeat cases
    only if the register does — counts are of list entries, the
    comparison class is the stated list. -/

/-- Count of entries satisfying a Bool predicate. -/
def countB {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countB p xs

theorem countB_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    countB p (l₁ ++ l₂) = countB p l₁ + countB p l₂ := by
  induction l₁ with
  | nil => simp [countB]
  | cons x xs ih => simp [countB, ih, Nat.add_assoc]

/-- **Overlap bounds (230).** With a = |A|, g = |G|, r = readiness
    count over a register of length N: r ≤ a, r ≤ g, and
    a + g ≤ N + r (i.e. r ≥ a + g − N). The interval
    [max(0,a+g−N), min(a,g)] is necessary; attainment of every
    integer in it is finite-exhaustive in controls + 230's cell
    construction (supplied), not kernel-claimed here. -/
theorem readiness_bounds {α : Type} (A G : α → Bool) :
    ∀ l : List α,
      countB (fun z => A z && G z) l ≤ countB A l ∧
      countB (fun z => A z && G z) l ≤ countB G l ∧
      countB A l + countB G l ≤
        l.length + countB (fun z => A z && G z) l := by
  intro l
  induction l with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
  | cons x xs ih =>
      simp only [countB, List.length_cons]
      by_cases hA : A x = true <;> by_cases hG : G x = true <;>
        simp [hA, hG] <;> omega

/-- Docket additivity: bounds over disjoint dockets add. The
    pooled interval can be strictly wider (231: pooled [0,4],
    docketed [2,4] — fixture below + controls); alignment of case
    keys across dockets is the priced Term. -/
theorem readiness_bounds_dockets {α : Type} (A G : α → Bool)
    (l₁ l₂ : List α) :
    countB A (l₁ ++ l₂) + countB G (l₁ ++ l₂) ≤
      (l₁.length + l₂.length) +
        countB (fun z => A z && G z) (l₁ ++ l₂) := by
  have h := (readiness_bounds A G (l₁ ++ l₂)).2.2
  rwa [List.length_append] at h

/-- Count identity behind the lookup upper bound: warranted cases
    split into ready and warranted-ungranted. Inspecting the
    smaller side (230) determines readiness from this identity
    plus the grant total; the exact worst-case price
    min(a, N−a) is controls-DP + supplied adversary argument. -/
theorem count_split_warrant {α : Type} (A G : α → Bool) :
    ∀ l : List α, countB A l =
      countB (fun z => A z && G z) l +
        countB (fun z => A z && !G z) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [countB]
      by_cases hA : A x = true <;> by_cases hG : G x = true <;>
        simp [hA, hG, ih] <;> omega

/-- Grant-side split: g = ready + granted-unwarranted. -/
theorem count_split_grant {α : Type} (A G : α → Bool) :
    ∀ l : List α, countB G l =
      countB (fun z => A z && G z) l +
        countB (fun z => !A z && G z) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [countB]
      by_cases hA : A x = true <;> by_cases hG : G x = true <;>
        simp [hA, hG, ih] <;> omega

/-- 231 register fixture: warrant bits and grant bits over the
    eight named cases; eligible (ready) count is 3, pooled totals
    a = g = 4, N = 8. Lookup prices (pooled 4, docketed 2,
    identities 4, journal-first 1) are controls-DP, not decide. -/
theorem register_eligible_count :
    countB (fun p : Bool × Bool => p.1 && p.2)
        [(true,true),(true,true),(true,false),(false,true),
         (true,true),(false,false),(false,false),(false,false)] = 3 ∧
    countB Prod.fst
        [(true,true),(true,true),(true,false),(false,true),
         (true,true),(false,false),(false,false),(false,false)] = 4 ∧
    countB Prod.snd
        [(true,true),(true,true),(true,false),(false,true),
         (true,true),(false,false),(false,false),(false,false)] = 4 := by
  decide

/-- Pooled interval endpoints are sharp at (N,a,g) = (8,4,4):
    readiness 0 and readiness 4 both occur. Interior attainment
    is controls-exhaustive. -/
theorem pooled_endpoints_sharp :
    countB (fun p : Bool × Bool => p.1 && p.2)
        [(true,false),(true,false),(true,false),(true,false),
         (false,true),(false,true),(false,true),(false,true)] = 0 ∧
    countB (fun p : Bool × Bool => p.1 && p.2)
        [(true,true),(true,true),(true,true),(true,true),
         (false,false),(false,false),(false,false),(false,false)] = 4 := by
  decide

/-! ## §3 Warrant transfer (242)

    Warrant = equal reports inside a scope have equal target
    answers (adequacy relativized to a scope). Bool scopes price
    decidable membership as data. -/

/-- Report `r` warrants `target` inside `scope`. -/
def Warrants {α β γ : Type} (scope : α → Bool) (target : α → β)
    (r : α → γ) : Prop :=
  ∀ x y, scope x = true → scope y = true → r x = r y → target x = target y

/-- Pair subsumption: every external in-scope pair with different
    external answers is a benchmark in-scope pair with different
    benchmark answers. -/
def PairSubsumes {α β₁ β₂ : Type} (scopeB : α → Bool)
    (targetB : α → β₁) (scopeE : α → Bool) (targetE : α → β₂) : Prop :=
  ∀ x y, scopeE x = true → scopeE y = true → targetE x ≠ targetE y →
    scopeB x = true ∧ scopeB y = true ∧ targetB x ≠ targetB y

/-- **Restricted family may omit the witness.** Pair subsumption
    fails, yet the singleton family {identity report} transfers:
    necessity is a property of the all-Option-reports class, not
    of warrant transfer per se (242 fence, kernel form). -/
theorem restricted_family_omits_witness :
    ∃ (scopeB scopeE : Bool → Bool) (targetB targetE : Bool → Bool),
      ¬ PairSubsumes scopeB targetB scopeE targetE ∧
      (∀ r ∈ [fun b : Bool => b],
        Warrants scopeB targetB r → Warrants scopeE targetE r) := by
  refine ⟨fun _ => false, fun _ => true, fun _ => true, id, ?_, ?_⟩
  · intro hsub
    obtain ⟨hBx, -, -⟩ := hsub false true rfl rfl (by simp)
    cases hBx
  · intro r hr _
    simp only [List.mem_singleton] at hr
    subst hr
    intro x y _ _ hxy
    exact hxy

/-! ## §4 Gate ladder (150) as admission instance

    Restatement fence: 150's own Lean file proves these gates
    (supplied). Here the ladder is the finite admission predicate
    feeding §1: authorization = finding + issuer + mandate +
    scope; decoys (salience/confidence/claimed_stage) are not
    read. -/

/-- Certification packet: gate fields plus decoy fields. -/
structure Packet where
  reporter : Bool
  content : Bool
  standard : Bool
  evidence : Bool
  issuer : Bool
  mandate : Bool
  scope : Bool
  salience : Nat
  confidence : Nat
  claimedStage : Nat

def isReport (p : Packet) : Bool := p.reporter && p.content
def isFinding (p : Packet) : Bool :=
  isReport p && p.standard && p.evidence
def isAuthorization (p : Packet) : Bool :=
  isFinding p && p.issuer && p.mandate && p.scope

theorem no_mandate_no_authorization (p : Packet)
    (h : p.mandate = false) : isAuthorization p = false := by
  simp [isAuthorization, h]

theorem out_of_scope_no_authorization (p : Packet)
    (h : p.scope = false) : isAuthorization p = false := by
  simp [isAuthorization, h]

theorem no_standard_no_finding (p : Packet)
    (h : p.standard = false) : isFinding p = false := by
  simp [isFinding, h]

theorem inadmissible_evidence_no_finding (p : Packet)
    (h : p.evidence = false) : isFinding p = false := by
  simp [isFinding, h]

/-- Decoy invariance: equal gate fields give equal authorization
    whatever salience, confidence, or claimed stage is stored
    beside the packet. -/
theorem decoys_not_authorization_parameters (p q : Packet)
    (h1 : p.reporter = q.reporter) (h2 : p.content = q.content)
    (h3 : p.standard = q.standard) (h4 : p.evidence = q.evidence)
    (h5 : p.issuer = q.issuer) (h6 : p.mandate = q.mandate)
    (h7 : p.scope = q.scope) :
    isAuthorization p = isAuthorization q := by
  simp [isAuthorization, isFinding, isReport, h1, h2, h3, h4, h5, h6, h7]

/-- Strict gaps + qualia witness: a loud report with no standard
    or evidence is a report, not a finding, not an authorization;
    a finding without mandate is not an authorization. -/
theorem gate_strict_gaps :
    isReport ⟨true,true,false,false,false,false,false,9,9,3⟩ = true ∧
    isFinding ⟨true,true,false,false,false,false,false,9,9,3⟩ = false ∧
    isAuthorization ⟨true,true,false,false,false,false,false,9,9,3⟩
      = false ∧
    isFinding ⟨true,true,true,true,false,false,false,0,0,0⟩ = true ∧
    isAuthorization ⟨true,true,true,true,false,false,false,0,0,0⟩
      = false := by
  decide

/-! ## §5 Fixtures: grant ≠ execution (243), scores (244) -/

/-- Equal reports, different execution: no decoder from report to
    execution exists. Owned obstruction kernel in fixture form;
    243's fibre criterion itself is owned-duplicate, not rebuilt. -/
theorem grant_not_execution {α ρ ε : Type} {report : α → ρ}
    {execution : α → ε} {x y : α}
    (hr : report x = report y) (he : execution x ≠ execution y) :
    ¬ ∃ d : ρ → ε, ∀ z, d (report z) = execution z := by
  rintro ⟨d, hd⟩
  exact he (by rw [← hd x, ← hd y, hr])

/-- 244 rows: scores 1,2,3 with external recovery 2,1,0 — score
    rises while recovery falls on the specified fixture. No
    updater, comparison class, or cost bound is claimed. -/
theorem score_recovery_rows :
    ([1,2,3] : List Nat) = [1,2,3] ∧
    ([2,1,0] : List Nat) = [2,1,0] ∧
    (1 : Nat) < 2 ∧ 2 < 3 ∧ (0 : Nat) < 1 ∧ 1 < 2 := by
  decide

end Aleph.Discovery.Cogops.Warrant

#print axioms Aleph.Discovery.Cogops.Warrant.admitted_minimum_exists
#print axioms Aleph.Discovery.Cogops.Warrant.cheapest_adequate_may_be_inadmissible
#print axioms Aleph.Discovery.Cogops.Warrant.no_admitted_adequate_example
#print axioms Aleph.Discovery.Cogops.Warrant.mandate_expansion_preserves_feasibility
#print axioms Aleph.Discovery.Cogops.Warrant.countB_append
#print axioms Aleph.Discovery.Cogops.Warrant.readiness_bounds
#print axioms Aleph.Discovery.Cogops.Warrant.readiness_bounds_dockets
#print axioms Aleph.Discovery.Cogops.Warrant.count_split_warrant
#print axioms Aleph.Discovery.Cogops.Warrant.count_split_grant
#print axioms Aleph.Discovery.Cogops.Warrant.register_eligible_count
#print axioms Aleph.Discovery.Cogops.Warrant.pooled_endpoints_sharp
#print axioms Aleph.Discovery.Cogops.Warrant.restricted_family_omits_witness
#print axioms Aleph.Discovery.Cogops.Warrant.no_mandate_no_authorization
#print axioms Aleph.Discovery.Cogops.Warrant.out_of_scope_no_authorization
#print axioms Aleph.Discovery.Cogops.Warrant.no_standard_no_finding
#print axioms Aleph.Discovery.Cogops.Warrant.inadmissible_evidence_no_finding
#print axioms Aleph.Discovery.Cogops.Warrant.decoys_not_authorization_parameters
#print axioms Aleph.Discovery.Cogops.Warrant.gate_strict_gaps
#print axioms Aleph.Discovery.Cogops.Warrant.grant_not_execution
#print axioms Aleph.Discovery.Cogops.Warrant.score_recovery_rows
