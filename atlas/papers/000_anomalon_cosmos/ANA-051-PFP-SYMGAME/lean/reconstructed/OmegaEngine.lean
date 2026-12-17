import PFP
import DiscreteStructures

/- ANA-051 slice 3: Omega forge/sieve/budget/triangle. Mined:
OmegaEngine.V3/E3/d0/curl/curl_d0/potential/exact_iff_curl_zero/residual/
l1Nat/l1_residual_lower/l1_residual_attained/min_residual_eq_abs_curl/
EdgeData/local_equations_can_fail_to_glue/Terms/Candidate/forge/
forge_supplies_terms/measuredDefect/sieve/Receipt/Progress/advance/Budget.
AuthorityEffect: None; exact Int/Nat; core only; claimed defect ignored. -/
namespace Ana051.Omega
inductive V3 where | v0 | v1 | v2 deriving DecidableEq, Repr
inductive E3 where | e0 | e1 | e2 deriving DecidableEq, Repr
/-- Discrete derivative (coboundary) of a vertex potential. -/
def d0 (s : V3 → Int) : E3 → Int
  | .e0 => s .v1 - s .v0
  | .e1 => s .v2 - s .v1
  | .e2 => s .v0 - s .v2
/-- Curl: oriented sum around the triangle. -/
def curl (x : E3 → Int) : Int := x .e0 + x .e1 + x .e2
theorem curl_d0 (s : V3 → Int) : curl (d0 s) = 0 := by
  simp [curl, d0]; omega
def potential (x : E3 → Int) : V3 → Int
  | .v0 => 0
  | .v1 => x .e0
  | .v2 => x .e0 + x .e1
theorem d0_potential_eq {x : E3 → Int} (h : curl x = 0) :
    d0 (potential x) = x := by
  have h' : x .e0 + x .e1 + x .e2 = 0 := h
  funext e; cases e <;> simp [d0, potential] <;> omega
/-- Exactness iff vanishing curl, on this finite triangle. -/
theorem exact_iff_curl_zero (x : E3 → Int) :
    (∃ s : V3 → Int, d0 s = x) ↔ curl x = 0 :=
  ⟨fun ⟨s, hs⟩ => hs ▸ curl_d0 s,
   fun h => ⟨potential x, d0_potential_eq h⟩⟩
def residual (x : E3 → Int) (s : V3 → Int) : E3 → Int :=
  fun e => x e - d0 s e
def l1Nat (r : E3 → Int) : Nat :=
  (r .e0).natAbs + (r .e1).natAbs + (r .e2).natAbs
theorem curl_residual (x : E3 → Int) (s : V3 → Int) :
    curl (residual x s) = curl x := by
  simp [curl, residual, d0]; omega
theorem natAbs_curl_le_l1 (r : E3 → Int) : (curl r).natAbs ≤ l1Nat r := by
  have h1 := Int.natAbs_add_le (r .e0 + r .e1) (r .e2)
  have h2 := Int.natAbs_add_le (r .e0) (r .e1)
  simp only [curl, l1Nat]; omega
/-- Sharp lower bound: no potential beats `|curl x|` in L1 residual. -/
theorem l1_residual_lower (x : E3 → Int) (s : V3 → Int) :
    (curl x).natAbs ≤ l1Nat (residual x s) := by
  have h := natAbs_curl_le_l1 (residual x s)
  rwa [curl_residual] at h
/-- Attainment: the explicit potential reaches the bound. -/
theorem l1_residual_attained (x : E3 → Int) :
    l1Nat (residual x (potential x)) = (curl x).natAbs := by
  have h0 : residual x (potential x) .e0 = 0 := by simp [residual, d0, potential]
  have h1 : residual x (potential x) .e1 = 0 := by
    simp [residual, d0, potential]; omega
  have h2 : residual x (potential x) .e2 = curl x := by
    simp [residual, d0, potential, curl]; omega
  simp [l1Nat, h0, h1, h2]
theorem min_residual_eq_abs_curl (x : E3 → Int) :
    (∃ s, l1Nat (residual x s) = (curl x).natAbs) ∧
    ∀ s, (curl x).natAbs ≤ l1Nat (residual x s) :=
  ⟨⟨potential x, l1_residual_attained x⟩, l1_residual_lower x⟩
/-- Concrete sharp example: `x = (2, -1, 4)`, curl `5`, optimum `5`. -/
theorem sharp_example :
    let x : E3 → Int := fun | .e0 => 2 | .e1 => -1 | .e2 => 4
    curl x = 5 ∧ l1Nat (residual x (potential x)) = 5 ∧
      ∀ s, 5 ≤ l1Nat (residual x s) := by
  refine ⟨rfl, ?_, fun s => ?_⟩
  · have h := l1_residual_attained
      (fun | .e0 => (2 : Int) | .e1 => -1 | .e2 => 4)
    simpa [curl] using h
  · have h := l1_residual_lower
      (fun | .e0 => (2 : Int) | .e1 => -1 | .e2 => 4) s
    simpa [curl] using h
/-- Local does not imply global: each edge equation is separately
    satisfiable for `x = (0,0,1)`, jointly they are not. -/
theorem local_not_global :
    let x : E3 → Int := fun | .e0 => 0 | .e1 => 0 | .e2 => 1
    (∀ e, ∃ s : V3 → Int, d0 s e = x e) ∧ ¬ ∃ s, d0 s = x := by
  constructor
  · intro e; cases e
    · exact ⟨fun _ => 0, rfl⟩
    · exact ⟨fun _ => 0, rfl⟩
    · exact ⟨fun | .v0 => 1 | .v1 => 0 | .v2 => 0, rfl⟩
  · rw [exact_iff_curl_zero]; decide

/-! ## Terms, candidate, forge, sieve -/
structure EdgeData where
  ab : Int
  bc : Int
  ca : Int
  deriving DecidableEq, Repr
def EdgeData.at (x : EdgeData) : E3 → Int
  | .e0 => x.ab | .e1 => x.bc | .e2 => x.ca
structure Potential where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr
def Potential.at (p : Potential) : V3 → Int
  | .v0 => p.a | .v1 => p.b | .v2 => p.c
structure Terms where
  locus : String
  original : EdgeData
  tolerance : Nat
  deriving DecidableEq, Repr
/-- A candidate is a proposal: terms it claims, a potential, and a
    claimed defect the sieve will ignore and recompute. -/
structure Candidate where
  holds_on : Terms
  id : Nat
  potential : Potential
  claimedDefect : Nat
  deriving DecidableEq, Repr
/-- The forge stamps proposals with the governing terms; it checks
    nothing and grants nothing. -/
def forge (terms : Terms) (proposals : List Potential) : List Candidate :=
  proposals.zipIdx.map fun (p, id) => ⟨terms, id, p, 0⟩
theorem forge_supplies_terms {terms : Terms} {proposals : List Potential}
    {c : Candidate} (h : c ∈ forge terms proposals) : c.holds_on = terms := by
  obtain ⟨⟨p, id⟩, _, rfl⟩ := List.mem_map.mp h; rfl
theorem forge_length (terms : Terms) (proposals : List Potential) :
    (forge terms proposals).length = proposals.length := by
  simp [forge]
def measuredDefect (terms : Terms) (c : Candidate) : Nat :=
  l1Nat (residual terms.original.at c.potential.at)
/-- Checked candidate: private constructor, produced only by `sieve`. -/
structure CheckedCandidate where
  private mk ::
  terms : Terms
  candidateId : Nat
  defect : Nat
/-- The sieve recomputes the defect against the governing terms and
    refuses term mismatch or excess defect. Claimed defect unused. -/
def sieve (terms : Terms) (c : Candidate) : Option CheckedCandidate :=
  if c.holds_on = terms ∧ measuredDefect terms c ≤ terms.tolerance then
    some ⟨terms, c.id, measuredDefect terms c⟩
  else none
theorem sieve_sound {terms : Terms} {c : Candidate} {k : CheckedCandidate}
    (h : sieve terms c = some k) :
    k.terms = terms ∧ k.candidateId = c.id ∧
      k.defect = measuredDefect terms c ∧ k.defect ≤ terms.tolerance ∧
      c.holds_on = terms := by
  unfold sieve at h; split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨rfl, rfl, rfl, hc.2, hc.1⟩
  · cases h
theorem sieve_refuses_term_mismatch {terms : Terms} {c : Candidate}
    (h : c.holds_on ≠ terms) : sieve terms c = none := by
  unfold sieve; rw [if_neg (fun hc => h hc.1)]
theorem sieve_refuses_excess_defect {terms : Terms} {c : Candidate}
    (h : terms.tolerance < measuredDefect terms c) :
    sieve terms c = none := by
  unfold sieve; rw [if_neg (fun hc => by omega)]
/-- Claiming a smaller defect cannot buy acceptance. -/
theorem sieve_ignores_claimed_defect (terms : Terms) (c : Candidate)
    (n : Nat) :
    (sieve terms { c with claimedDefect := n }).map (·.defect) =
      (sieve terms c).map (·.defect) := by
  unfold sieve measuredDefect; split <;> simp_all
/-- Scoped receipt: minted only from a checked candidate, scoped to
    exactly its terms; a receipt alone has no standing elsewhere. -/
structure ScopedReceipt where
  private mk ::
  terms : Terms
  candidateId : Nat
  defect : Nat
def receiptOf (k : CheckedCandidate) : ScopedReceipt :=
  ⟨k.terms, k.candidateId, k.defect⟩
theorem receipt_scoped (k : CheckedCandidate) :
    (receiptOf k).terms = k.terms ∧ (receiptOf k).candidateId = k.candidateId ∧
      (receiptOf k).defect = k.defect := ⟨rfl, rfl, rfl⟩
/-- A receipt minted under one set of terms does not transfer: scope
    mismatch is visible in the receipt itself. -/
theorem receipt_scope_mismatch {k : CheckedCandidate} {terms : Terms}
    (h : terms ≠ k.terms) : (receiptOf k).terms ≠ terms :=
  fun he => h he.symm

/-! ## Bound sieve and scoped receipt (authority audit repair)
The legacy `sieve` above checks a candidate against caller-supplied
`terms`; `forge` can stamp any terms onto any potential, so
`holds_on = terms` is not provenance.  `sieveBound` checks against a
`GoverningTerms` that must occur in an explicit registry (the trust
boundary, named) and binds source/checker/context/epoch into the
checked candidate and its receipt.  Receipts verify only in their own
context/epoch; replay and stale receipts fail. -/
theorem forge_can_stamp_any_terms (terms : Terms) (pot : Potential) :
    ∃ c ∈ forge terms [pot], c.holds_on = terms ∧ c.potential = pot :=
  ⟨⟨terms, 0, pot, 0⟩, by simp [forge], rfl, rfl⟩
structure GoverningTerms where
  terms : Terms
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
  deriving DecidableEq, Repr
structure CandidateSubmission where
  candidate : Candidate
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
  deriving DecidableEq, Repr
structure CheckedCandidateBound where
  private mk ::
  terms : Terms
  candidateId : Nat
  defect : Nat
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
def sieveBound (registry : List GoverningTerms) (gov : GoverningTerms)
    (sub : CandidateSubmission) : Option CheckedCandidateBound :=
  if gov ∈ registry ∧ sub.candidate.holds_on = gov.terms ∧
      measuredDefect gov.terms sub.candidate ≤ gov.terms.tolerance ∧
      sub.sourceId = gov.sourceId ∧ sub.checkerId = gov.checkerId ∧
      sub.contextId = gov.contextId ∧ sub.epoch = gov.epoch then
    some ⟨gov.terms, sub.candidate.id,
      measuredDefect gov.terms sub.candidate,
      sub.sourceId, sub.checkerId, sub.contextId, sub.epoch⟩
  else none
theorem sieveBound_sound {registry : List GoverningTerms}
    {gov : GoverningTerms} {sub : CandidateSubmission}
    {k : CheckedCandidateBound}
    (h : sieveBound registry gov sub = some k) :
    gov ∈ registry ∧ k.terms = gov.terms ∧
      k.candidateId = sub.candidate.id ∧
      k.defect = measuredDefect gov.terms sub.candidate ∧
      k.defect ≤ gov.terms.tolerance ∧ k.sourceId = gov.sourceId ∧
      k.checkerId = gov.checkerId ∧ k.contextId = gov.contextId ∧
      k.epoch = gov.epoch := by
  unfold sieveBound at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨hc.1, rfl, rfl, rfl, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · cases h
theorem sieveBound_refuses_unregistered {registry : List GoverningTerms}
    {gov : GoverningTerms} {sub : CandidateSubmission}
    (h : gov ∉ registry) : sieveBound registry gov sub = none := by
  unfold sieveBound; rw [if_neg (fun hc => h hc.1)]
theorem sieveBound_refuses_context {registry : List GoverningTerms}
    {gov : GoverningTerms} {sub : CandidateSubmission}
    (h : sub.contextId ≠ gov.contextId) :
    sieveBound registry gov sub = none := by
  unfold sieveBound; rw [if_neg (fun hc => h hc.2.2.2.2.2.1)]
theorem sieveBound_refuses_stale {registry : List GoverningTerms}
    {gov : GoverningTerms} {sub : CandidateSubmission}
    (h : sub.epoch ≠ gov.epoch) :
    sieveBound registry gov sub = none := by
  unfold sieveBound; rw [if_neg (fun hc => h hc.2.2.2.2.2.2)]
theorem sieveBound_refuses_excess {registry : List GoverningTerms}
    {gov : GoverningTerms} {sub : CandidateSubmission}
    (h : gov.terms.tolerance < measuredDefect gov.terms sub.candidate) :
    sieveBound registry gov sub = none := by
  unfold sieveBound; rw [if_neg (fun hc => by omega)]
/-- Bound scoped receipt: minted only from a bound checked candidate,
    carrying the full binding. -/
structure ScopedReceiptBound where
  private mk ::
  terms : Terms
  candidateId : Nat
  defect : Nat
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
def receiptBoundOf (k : CheckedCandidateBound) : ScopedReceiptBound :=
  ⟨k.terms, k.candidateId, k.defect, k.sourceId, k.checkerId,
    k.contextId, k.epoch⟩
def verifyReceiptBound (registry : List GoverningTerms)
    (gov : GoverningTerms) (contextId epoch : Nat)
    (r : ScopedReceiptBound) : Bool :=
  decide (gov ∈ registry ∧ r.terms = gov.terms ∧
    r.defect ≤ gov.terms.tolerance ∧ r.sourceId = gov.sourceId ∧
    r.checkerId = gov.checkerId ∧ r.contextId = gov.contextId ∧
    r.epoch = gov.epoch ∧ r.contextId = contextId ∧ r.epoch = epoch)
theorem verifyReceiptBound_replay_context
    {registry : List GoverningTerms} {gov : GoverningTerms}
    {contextId epoch : Nat} {r : ScopedReceiptBound}
    (h : r.contextId ≠ contextId) :
    verifyReceiptBound registry gov contextId epoch r = false := by
  unfold verifyReceiptBound
  rw [decide_eq_false (fun hc => h hc.2.2.2.2.2.2.2.1)]
theorem verifyReceiptBound_stale
    {registry : List GoverningTerms} {gov : GoverningTerms}
    {contextId epoch : Nat} {r : ScopedReceiptBound}
    (h : r.epoch ≠ epoch) :
    verifyReceiptBound registry gov contextId epoch r = false := by
  unfold verifyReceiptBound
  rw [decide_eq_false (fun hc => h hc.2.2.2.2.2.2.2.2)]
theorem verifyReceiptBound_of_sieveBound
    {registry : List GoverningTerms} {gov : GoverningTerms}
    {sub : CandidateSubmission} {k : CheckedCandidateBound}
    (h : sieveBound registry gov sub = some k) :
    verifyReceiptBound registry gov gov.contextId gov.epoch
      (receiptBoundOf k) = true := by
  obtain ⟨hreg, hterms, -, -, hdef, hsrc, hchk, hctx, hepoch⟩ :=
    sieveBound_sound h
  unfold verifyReceiptBound receiptBoundOf
  exact decide_eq_true ⟨hreg, hterms, hdef, hsrc, hchk, hctx, hepoch,
    hctx, hepoch⟩
/-! ## Triangle repair and holonomy link -/
/-- Curl is the holonomy of the three oriented edge increments
    (canonical `Discrete.holonomy`). -/
theorem curl_eq_holonomy (x : E3 → Int) :
    curl x = Ana051.Discrete.holonomy [x .e0, x .e1, x .e2] := by
  simp [curl, Ana051.Discrete.holonomy]
/-- One repair step (replace potential by the explicit `potential`)
    reaches defect `|curl x|`; zero defect is reached iff `curl x = 0`.
    Termination of the step does not imply zero defect when curl ≠ 0:
    the residual lower bound forbids it for every potential. -/
theorem triangle_repair_defect (x : E3 → Int) :
    l1Nat (residual x (potential x)) = (curl x).natAbs ∧
    (l1Nat (residual x (potential x)) = 0 ↔ curl x = 0) ∧
    ∀ s, curl x ≠ 0 → 0 < l1Nat (residual x s) := by
  refine ⟨l1_residual_attained x, ?_, fun s hc => ?_⟩
  · rw [l1_residual_attained]
    constructor
    · intro h
      exact Int.natAbs_eq_zero.mp h
    · intro h; rw [h]; rfl
  · have h := l1_residual_lower x s
    have : 0 < (curl x).natAbs := Int.natAbs_pos.mpr hc
    omega

/-! ## Finite budget and strict progress
    (mined: `Budget`, `budget_routes_to_unknown`, `Progress`, `advance`,
    `advance_has_bound_and_strict_descent`, `exhausted_is_resource_unknown`) -/
/-- Spend exact units; insufficient budget refuses rather than
    fabricating a result (exhaustion is resource-unknown, not failure
    of the claim). -/
def spend (budget cost : Nat) : Option Nat :=
  if cost ≤ budget then some (budget - cost) else none
theorem spend_sound {budget cost rest : Nat}
    (h : spend budget cost = some rest) :
    cost ≤ budget ∧ rest + cost = budget := by
  unfold spend at h; split at h
  · rename_i hc; injection h with h; subst h; omega
  · cases h
theorem spend_refuses_over_budget {budget cost : Nat}
    (h : budget < cost) : spend budget cost = none := by
  unfold spend; rw [if_neg (by omega)]
theorem spend_positive_decreases {budget cost rest : Nat}
    (h : spend budget cost = some rest) (hc : 0 < cost) : rest < budget := by
  have := spend_sound h; omega
/-- Run unit-cost steps; `none` once the finite budget is exhausted. -/
def runSteps : Nat → Nat → Option Nat
  | budget, 0 => some budget
  | budget, steps + 1 =>
      match spend budget 1 with
      | some rest => runSteps rest steps
      | none => none
theorem runSteps_exact (budget steps : Nat) (h : steps ≤ budget) :
    runSteps budget steps = some (budget - steps) := by
  induction steps generalizing budget with
  | zero => simp [runSteps]
  | succ n ih =>
    have h1 : 1 ≤ budget := by omega
    simp only [runSteps, spend, if_pos h1]
    have hstep := ih (budget - 1) (by omega)
    rw [hstep]; congr 1; omega
/-- Finite exhaustion: more unit steps than budget always refuses. -/
theorem budget_exhaustion (budget steps : Nat) (h : budget < steps) :
    runSteps budget steps = none := by
  induction steps generalizing budget with
  | zero => omega
  | succ n ih =>
    cases budget with
    | zero => rfl
    | succ b =>
      simp only [runSteps, spend]
      rw [if_pos (by omega : 1 ≤ b + 1)]
      simp only [Nat.add_sub_cancel]
      exact ih b (by omega)
structure Progress where
  defect : Nat
  budget : Nat
  deriving DecidableEq, Repr
/-- Advance only on strict defect descent paid from budget. -/
def advance (s : Progress) (newDefect cost : Nat) : Option Progress :=
  if newDefect < s.defect ∧ cost ≤ s.budget then
    some ⟨newDefect, s.budget - cost⟩
  else none
theorem advance_strict_descent {s t : Progress} {d cost : Nat}
    (h : advance s d cost = some t) :
    t.defect < s.defect ∧ t.budget + cost = s.budget := by
  unfold advance at h; split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨hc.1, by dsimp only; omega⟩
  · cases h
theorem advance_refuses_no_progress {s : Progress} {d cost : Nat}
    (h : s.defect ≤ d) : advance s d cost = none := by
  unfold advance; rw [if_neg (fun hc => by omega)]
/-- Strict descent bounds the number of advances by the initial defect:
    a chain of `n` advances drops defect by at least `n`. -/
theorem descent_bounds_steps {s t : Progress} {d cost : Nat}
    (h : advance s d cost = some t) : t.defect + 1 ≤ s.defect := by
  have := (advance_strict_descent h).1; omega
end Ana051.Omega
