**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (snapshot_revision from DER-08 packet)

**Exact source spans**:
- DER-08 packet: `dag/derivation_dag.json` lines 11236–11236 (blob `b6fec73c6511a4a13fb042c6617a9dfc1c6e1435aa87085636f74571a036774a`)
- Closure section: `atlas/archive/000_genesis/paper/paper.md` lines 61–86 and lines 148–182 (PolicyTerminal definition and `policy_terminal_separates` theorem)
- R2L regime: `atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Basic.lean` lines 197–217
- TFQ-0385 counterexample: `dag/derivations/02_genesis/tfq_0385_rule_can_erase_separation.md` lines 1–44

**Participants**: 
- Reading L (initial challenge with two data, empty form table, sole pair (0,1) already in requirement store)
- Reading F (initial challenge with three data, pair (1,2) in store)
- The "fresh-target search" reader (task: "find a fresh collapsed pair")
- The "requirement checker" reader (task: "check every stored requirement")
- The unary-mark response operator

**Permitted observations/operations**:
- Response items: add datum, add form, add instance, add uniform rule (cost: 1 unit each)
- A response must: apply successfully, separate the target pair, preserve all earlier requirements
- Unary mark: plug a datum into a unary form's hole to separate a pair
- PolicyTerminal check: `∀ i j, i < j → j < r.data → ¬ separable r i j → ¬ ∃ delta, validResponse r i j delta`

**Question**: When has a finite Genesis run *actually finished*—i.e., reached a state where no further progress is possible *and* all stored requirements are satisfied *and* this state is stable?

---

### Worked positive case: A run that actually finishes

**Setup**: Start from R2F (3 data, empty forms/instances/rules, requirement `[(1,2)]`).  
**Round 1**: Add unary form `F₀`, add instance `F₀(1)`. This separates (1,2) because hole at 1 accepts, hole at 2 rejects. Store becomes `[(1,2)]` (satisfied).  
**Round 2**: Target fresh pair (0,1). Add instance `F₀(0)`. Separates (0,1). Store `[(1,2), (0,1)]`.  
**Round 3**: Target fresh pair (0,2). Already separated by `F₀` (0 accepts, 2 rejects). No new item needed—but the policy requires a response item per round, so add a redundant item (e.g., a second unary form with no instances). Store `[(1,2), (0,1), (0,2)]`.  
**Termination**: All 3 pairs separated. `PolicyTerminal` holds: no unresolved pair admits a valid response. The run has *actually finished*—requirements satisfied, search stops, state stable.

**Lean witness**: `policy_terminal_separates` (Paper.lean:148–182) proves that if `wf`, all `reqs` satisfied, and `PolicyTerminal`, then all pairs separated.

---

### Closest case that breaks the inference: R2L — the empty fresh-target run

**Setup**: R2L = `⟨2, [], [], [], [(0,1)]⟩` (Basic.lean:208–212). Two data, empty form table, sole pair `(0,1)` already in store.  
**Fresh-target search**: "Find a fresh collapsed pair." Both profiles empty → no fresh target exists. Search returns **no move**.  
**Requirement checker**: "Check every stored requirement." Pair `(0,1)` is **not separated** (profiles equal).  
**Unary-mark response**: Cannot apply—no forms exist to mark with.  
**Result**: The fresh-target search stops *immediately* (0 rounds). By the "search stopped" premise, one might declare the run "finished." But the stored requirement is **unsatisfied**. The run is maximal *for the fresh-target policy* but not *for the overall Genesis objective*.

**Paper.md's own words** (closure section):
> "Try the initial Reading L challenge *before* that first response. In `R2L` the store already contains the sole pair `(0,1)`, and the form table is empty. Both profiles are empty. There is no fresh target for a first closure round, so the empty fresh-target run is maximal while the stored pair is unresolved. The count still gives `2(1+0)=2`. A search budget introduces a separate reason for a run to stop."

**This is the counterexample to using "the search stopped" as a completion rule**: the search can stop (no fresh target) while requirements remain unsatisfied.

---

### Second breaking case: Rule-erasure (TFQ-0385) — progress that undoes separation

**Setup**: Two data, one unary form `F₀`, one instance `F₀(0)`. Pair `(0,1)` separated (0 accepts, 1 rejects).  
**Response**: Add uniform rule `AdmitRuleAll(0)` (declares all instances of `F₀` valid).  
**Result**: Both data now pass `F₀`. Pair `(0,1)` **re-collapses**. Store grew (rule added) but distinction vanished.  
**TFQ-0385's words**: "adding an admitted uniform rule can erase a prior separation... raw admission does not enforce requirement-preserving acceptance."

**This breaks the inference** that "store growth + search stop = finished." The run can appear to progress (more items in response) while losing ground on the actual objective (separation).

---

### The additional conditions under which "search stopped" implies completion

From DER-08 and the paper, the rule *"if the fresh-target search stops, the run has finished"* is **only valid** when:

1. **All stored requirements are already satisfied** (`∀ q ∈ r.reqs, separable r q.1 q.2`) — *explicitly required by `policy_terminal_separates`*
2. **The regime is `PolicyTerminal`** — no valid response exists for any unresolved pair
3. **Preservation holds for all possible responses** — the "requirement-preserving acceptance" condition that raw admission violates (TFQ-0385)
4. **The run is not budget-stopped** — distinguished from "search stopped" in paper.md: "A search budget introduces a separate reason for a run to stop"

**DER-08's stronger bound** (quotient_refinement_bound: `m ≤ n - 1` when `1 ≤ c₀`) uses **per-step class-count growth** (`c + 1 ≤ c'`), which *excludes* the re-collapse case (RT-09 witness: `rt09_unrequested_pair_recollapse_witness` where "appending an instance of an existing form can re-collapse an unrequested pair"). Supplying a new instance of an *existing* form need not give class-count growth.

---

### What a second reader can inspect

| Artifact | Location | What it shows |
|----------|----------|---------------|
| **R2L definition & wf proof** | `Basic.lean:208–217` | The regime where fresh-target search has no move but requirement unsatisfied |
| **`PolicyTerminal` def & `policy_terminal_separates`** | `Paper.lean:148–182` | The theorem that *requires* satisfied reqs + terminal = all separated |
| **TFQ-0385 Lean theorem** | `lean4/UniformRuleErasesSeparation.lean` | Class count 2 → 1 after `AdmitRuleAll`; separation erased |
| **DER-08 Lean theorems** | `lean4/MinimalSeparation.lean` | `quotient_refinement_bound`, `rt09_unrequested_pair_recollapse_witness`, `rt09_fresh_form_strictly_refines_all_pairs` |
| **Executable counterexample** | `code/tests/test_eschaton.py` | Runs the R2L case; shows empty fresh-target search with unresolved pair |

---

### Unresolved term

**`validResponse` preservation clause** (Basic.lean:197–201):
```lean
def validResponse (r : Regime) (i j : Nat) (δ : List Item) : Prop :=
  ∃ s, applyDelta r δ = some s ∧ separable s i j ∧
    ∀ q ∈ r.reqs, separable s q.1 q.2
```
The condition `∀ q ∈ r.reqs, separable s q.1 q.2` is the **requirement-preserving** guard. TFQ-0385 shows that *admitting a uniform rule* (an allowed response item) can violate this guard. The corpus has not yet defined a restricted admission API that *enforces* this guard. DER-08's round bound assumes class-count growth (which implies preservation), but the general Regime4 transition system (DER-24) admits steps that don't grow class count. The question **"when has a finite Genesis run actually finished?"** remains open for the general transition system until a preservation-enforcing admission policy is formalized and its terminal states characterized.

---

**Answer in one sentence**: A finite Genesis run has *actually finished* **iff** the regime is well-formed, every stored requirement is satisfied, the regime is `PolicyTerminal` (no valid response exists for any unresolved pair), **and** the admission policy guarantees that all possible responses preserve existing separations—conditions that hold for the quotient-refinement policy (DER-08) but **fail** for the raw admission policy (TFQ-0385) and for the fresh-target search started in R2L (where search stops with requirements unsatisfied).