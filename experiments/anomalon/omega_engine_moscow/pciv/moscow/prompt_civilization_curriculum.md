# Prompt civilization: one curriculum

**AuthorityEffect:** None. The lesson notes, notebooks, and storyboards in this folder stay the laboratory. This file is the order in which to use them. A check answered here is the lesson’s own distinction. It does not mint a proof.

Eleven lessons, three tracks. Each lesson names a Rust or Python seam in its concept note. Do the concept, then the notebook, then the storyboard if you are recording. Stop a lesson when its falsifier fires for the reason the lesson names.

## Track 400. What a prompt is, and what may change

### 00. One genome, many runs

Seam named in the lesson: `core_prompt_civilization::record`.

A governed prompt is `PromptGenomeV1`. Running it is `ExecutionOccurrenceV1`. One thousand executions of an unchanged string are one thousand occurrences and one genome. `prompt_id` is SHA-256 over canonical JSON under `core-sorted-json-no-float-v1`. Timestamps, runtime metrics, and execution history stay outside that hash, so a rerun does not mint a new identity. `F-GENOME-02` is the refusal of that inflation.

The text is split. System framing, type fences, and claim-hygiene directives are canalized. The plastic scaffold is the only part a later mutation may edit.

Check: say which fields are outside `prompt_id`, and why a second execution is not a second genome.

### 01. Two graphs

Seam: `core_prompt_civilization::genealogy`.

Causal descent lives on the inheritance DAG. Its edge kinds are `DirectMutation`, `Repair`, and `Retry`. A citation of a precedent lives on the reference graph. A citation does not change topological generation, parent links, or ancestral PageRank. `F-LINEAGE-01` refuses a reference edge injected into the inheritance DAG.

The causal graph stays a descent graph because association is not allowed to add an edge there. Acyclicity is a property of that separation, not a hope about citations.

Check: point at one edge that may be ancestral and one that must not be.

### 02. The forge edits the scaffold only

Seam: `core_prompt_civilization::forge`.

A candidate mutation is `MutationOperatorCandidateV1`: `Substitute`, `Append`, or `Prune`, on a declared byte span. Spans inside `protected_spans` are refused with `PROTECTED_SPAN_MUTATION_REFUSED`. That refusal is `F-BIO-03`.

Canalized framing is not edited because the population is not allowed to evolve its own contract. The forge rejects a cross-boundary edit by the span check, before the new text is admitted as a child genome.

Check: mark one span that may change and one that must return `PROTECTED_SPAN_MUTATION_REFUSED`.

### 03. A failure walks back, and then it fades

Seam: `core_prompt_civilization::immunity`.

A receipt with Φ₁ > 0 or Γ₂ > 0 can mint an antibody. The antibody is inherited forward and backward along the inheritance DAG. The walk is at most 10 hops. The weight at hop d is (1/2)^d. An intermediate node may not reset the hop counter or amplify the weight. That reset is `F-IMMUNE-09`.

The bound is there so a new child failure does not flood a distant ancestor at full strength.

Check: compute (1/2)^d at d = 0, 1, and 10, and say what an intermediary is forbidden to do to the counter.

## Track 410. Who is kept, who is credited, what is remembered

### 04. Fitness is a vector of rationals

Seam: `core_prompt_civilization::fitness`.

A genome carries a fitness vector in ℚ: accuracy, compliance, latency, cost, as exact p/q. A dominates B when A is at least B in every coordinate and strictly greater in one. An honest contract refusal counts as compliance, not as a failed prompt. A comparison that needs a floating-point rounding is refused. That refusal is `F-SELECT-01`.

Check: give two vectors where neither dominates, and one case where a refusal is compliance.

### 05. Credit flows backward, and it does not promote

Seam: `core_prompt_civilization::rank`. Contract named in the lesson: `core.spectral.pagerank.v2`.

Inverse lineage PageRank sends importance from high-performing descendants back to the ancestor genomes that preceded them. The fixed point is exact over ℚ. Iteration stops when the rational duality-gap certificate in that contract holds. The score allocates human review. `F-RANK-01` forbids reading the score as a license to promote or to call the ancestor proved.

Check: name what the score may buy (review time) and what it may not buy (authority).

### 06. Precedents match in order, then evaporate

Seam: `core_prompt_civilization::matching`.

Retrieval is lexicographic on domain tags, task signatures, and context keys. It is deterministic so a replay finds the same precedent. Citation weight decays by epoch half-life H: W(t) = W₀ · (1/2)^(t/H). Using a precedent again reuses that precedent’s age. It does not reset the decay clock. That reset is `F-BIO-04`.

Check: say why a retrieved old precedent is still old.

## Track 420. The population, the quarantine, the log, the islands

### 07. Three reserves, and the leftover seats

Seam: `core_prompt_civilization::forge`.

The working population is split into disjoint buckets: frontier 3/5, unmeasured 1/4, baseline 3/20. Seats are integers by the largest-remainder method: take the whole seats, then give the leftover seats to the largest fractional parts, in a fixed order. `F-BIO-05` refuses a high-scoring frontier candidate that consumes the unmeasured or baseline quota.

The unmeasured reserve exists so the population cannot become only the current winners.

Check: for a cap of 20, write the integer seats 12, 5, and 3, and say which falsifier fires if the frontier takes a fourth kind of seat from the unmeasured bucket. (3/5 · 20 = 12, 1/4 · 20 = 5, 3/20 · 20 = 3.)

### 08. Taint goes forward. A broken rule is disarmed everywhere.

Seam: `core_prompt_civilization::immunity`.

If a parent genome is compromised, the taint follows causal descendants on the inheritance DAG. Siblings that are not descendants, and ancestors, are not in that forward fixpoint. `F-RES-07` refuses a taint calculation that leaks onto those collateral branches.

Disarming a broken system directive is a different act. The rule is turned off globally. The causal history is not erased.

Check: draw a parent with two children and taint one child. Say which nodes are quarantined and which are not.

### 09. The log can be replayed without calling the model again

Seam named in the lesson: `operating_system.python.adapters.prompt_civ.event_log`.

Each evolutionary event gets a producer-minted UUIDv5. The payload hash `payload_sha256` is checked apart from the envelope. Payloads sit in content-addressed storage, so the same bytes are not stored twice. `F-EVT-01`: after a crash, replaying the log rebuilds the population and does not issue new provider calls.

Check: say who mints the event id, and what a replay is forbidden to call.

### 10. Islands, crossover, and an open bill

Planning reference named in the lesson: `EPIC-OE-PROMPT-CIV-003`. This lesson is the v0.2 frontier, not a closed theorem.

Several islands evolve with limited migration, so a local optimum on one island is not the whole population. Crossover swaps homologous blocks of the plastic scaffold between non-dominated genomes. Canalized spans stay put, for the same reason as lesson 02. Intelligence metabolism is the budget: provider calls, tokens, and the other costs the island is allowed to spend.

The horizon stays open. Migration policy, crossover, and the metabolic budget are the named next work, not a claim that a run has finished them.

Check: say which bytes a crossover may swap, and why an island is allowed to be wrong for a while.

## Order

400.00, 400.01, 400.02, 400.03, then 410.04, 410.05, 410.06, then 420.07, 420.08, 420.09, 420.10.

Do not start 03 before 01: antibodies walk the inheritance DAG, and that DAG is not the citation graph. Do not start 05 before 01 and 04: the rank is on the causal graph and the fitness vectors are rational. Do not start 08 before 01: forward taint is only as clean as the descent edges. Do not start 10 before 02: crossover is a mutation of the scaffold.
