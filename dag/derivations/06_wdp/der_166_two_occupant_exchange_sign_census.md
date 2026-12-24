---
id: "DER-166"
code: "FINITE-COMPUTATION-TWO-OCCUPANT-EXCHANGE-SIGN-INDEX"
title: "Bounded census: two-occupant exchange rephasing on all 1,098 labelled graphs with 2 to 5 sites"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "ca256ff3-9f01-5af2-8af1-72c532558aeb"
spine_rung: "2"
dag_layer: "3_FINITE_OBSTRUCTION_AND_GAUGE"
parents:
  - "DER-155"
  - "OWE-01"
children: []
ledger_rows:
  - "N27"
  - "N28"
  - "N29"
  - "N30"
  - "N31"
  - "OQ-02"
  - "RT-04"
lean_module: "WitnessedDifference.SignedGraphBalance"
lean_file: "fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_signed_graph_balance_verification.json"
lean_theorems:
  - "odd_closed_walk_no_gauge"
  - "even_of_gauge"
rust_checks:
  - "code/rust/checks/checks_g06/bin/check_exchange_sign_index.rs"
  - "code/rust/checks/checks_g06/tests/test_check_exchange_sign_index.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/tests/spine/distinction.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-166: Bounded census: two-occupant exchange rephasing on all 1,098 labelled graphs with 2 to 5 sites

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-166` (`FINITE-COMPUTATION-TWO-OCCUPANT-EXCHANGE-SIGN-INDEX`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `3_FINITE_OBSTRUCTION_AND_GAUGE`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: FINITE_COMPUTATION: a bounded census with re-verified certificates, together with two Lean statements of DER-155 that the certificates instantiate. It is not a general theorem, not an operational specification and not a performed witnessing of any physical exchange.
- **Source**: `research/exchange_coefficients/` (`bipartite_index.py`, `EXCHANGE_SIGN_INDEX.md`) at `19L57G1@217130a`. The check script is written anew from what those files state and compute. The Lean module is the one of DER-155; this node adds no Lean statement.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> FINITE_COMPUTATION. Enumerated every labelled simple graph on 2, 3, 4 and 5 sites (2+8+64+1024 = 1098, edgeless included, no isomorphism quotient); for each, built the configuration graph on sorted two-occupant configurations (hop along a graph edge, ordered-occupancy sign; label true when the amplitude is +1) and searched for a diagonal +1/-1 rephasing. Each verdict carries a certificate re-verified by an independent function: a rephasing (edge by edge) or a closed configuration walk with odd label xor (step by step). Cost measure: graphs examined, 1098. Counts: 249 bipartite and rephasable, 177 bipartite and obstructed, 672 nonbipartite and obstructed, 0 nonbipartite and rephasable. Observed on these 1,098 graphs: the search verdict equals the condition that every site component is a path or isolated site (249 such graphs, 0 disagreements between two independent code paths); an exhaustive assignment search agrees on the 74 graphs with at most 4 sites. The condition bipartite alone disagrees with the search on 177 graphs; the smallest is the 4-site star with edges (0,1),(0,2),(0,3). The odd certificates instantiate odd_closed_walk_no_gauge of DER-155, and the 330 fundamental closed walks of the rephasable graphs are instances of even_of_gauge; the certificate here is any nonempty closed walk with odd xor, whereas the legacy one is a simple cycle of length at least 4; the configuration-graph construction is not in that module. A pass does not show any statement for 6 or more sites, a general rephasability criterion, other occupant numbers, other basis changes or other coefficient conventions. Source: research/exchange_coefficients/ (bipartite_index.py, EXCHANGE_SIGN_INDEX.md) at 19L57G1@217130a.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The bound: every labelled simple graph on 2, 3, 4 and 5 sites, edgeless graphs included, with no isomorphism quotient.
- The occupant number: two occupants, at most one per site.
- The coefficient convention: a hop along a graph edge with the ordered-occupancy sign; a configuration edge is labelled true when the amplitude is +1.
- The class of basis changes: diagonal +1/-1 rephasings only.

### 1.4 Definitions

- The *configuration graph* of a site graph has the sorted two-element subsets of the sites as vertices; two configurations are joined when one occupant hops along a site edge and the other stays. Each configuration edge carries a Boolean label `c`.
- A *rephasing* (gauge) is a map `α` from configurations to Bool with `α u xor α v = c` on every configuration edge. In the Lean module of DER-155: `Gauge es α := ∀ e ∈ es, (α e.u ^^ α e.v) = e.c`.
- A closed walk is *odd* when the xor of its labels is true (`parity w = true`); `EvenClosed es` says every closed walk on the graph has even label xor.
- A *linear forest* is a graph every component of which is a path or an isolated site.

### 1.5 Results

1. **Census.** 2 + 8 + 64 + 1024 = 1098 graphs were enumerated. For each, the configuration graph was built and a rephasing was searched for. Each verdict carries a certificate that an independent function re-verifies: a rephasing (edge by edge) or a closed configuration walk with odd label xor (step by step).
2. **Counts.** 249 bipartite and rephasable; 177 bipartite and obstructed; 672 nonbipartite and obstructed; 0 nonbipartite and rephasable.
3. **Observed on these 1,098 graphs.** The search verdict equals the condition that every site component is a path or an isolated site (249 such graphs, 0 disagreements between two independent code paths). An exhaustive assignment search agrees on the 74 graphs with at most 4 sites.
4. **Bipartite is not the condition.** The condition "site graph bipartite" disagrees with the search on 177 graphs; the smallest is the 4-site star with edges (0,1), (0,2), (0,3).
5. **Relation to the Lean statements.** The odd certificates instantiate `odd_closed_walk_no_gauge` of DER-155 (a closed walk on the graph with odd parity excludes every gauge), and the 330 fundamental closed walks of the rephasable graphs are instances of `even_of_gauge` (a gauge makes every closed walk even). The certificate here is any nonempty closed walk with odd xor, whereas the legacy one is a simple cycle of length at least 4. The configuration-graph construction is not in the Lean module.

### 1.6 Task, comparison class and cost measure

No minimum is claimed. The one cost figure of the node is the size of the computation. **Task**: decide, with a certificate, whether a diagonal +1/-1 rephasing exists for the two-occupant configuration graph of each graph in the bound. **Comparison class**: none; this is a count of work done, not a lower bound. **Cost measure**: graphs examined, 1098. "The smallest" in item 4 means fewest sites among the 177 disagreeing graphs of this census.

### 1.7 What is forced and what is admitted

**Forced, given the admissions.** Within the bound, the counts of items 2 to 4 are reproduced by the check script and every verdict has a re-verified certificate. The two Lean statements hold for every edge list; that the certificates are instances of them is a reading of the certificates, and the configuration-graph construction that produces the edge lists is Python only.

**Admitted.** The bound, the occupant number, the coefficient convention and the class of basis changes. The host admission (OWE-01) enters through the two Lean statements.

### 1.8 What this node does not show

A pass does not show, as the DAG statement lists:

- any statement for 6 or more sites;
- a general rephasability criterion (the agreement with the linear-forest condition is observed on these 1,098 graphs only);
- other occupant numbers;
- other basis changes;
- other coefficient conventions.

No physical reading is attached: the census is about sign tables of a declared finite construction.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.SignedGraphBalance`, file `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean`.
- **Imports**: none (Lean core only). No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_signed_graph_balance_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `97ec51c40904692327e124007901873ec6077a88e6d742f7882baa7ee0429cf9` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 43 theorems of the module; 2 are bound to this node in the DAG.
  The module and the receipt are shared with DER-155, which carries the other statements; this node binds only the two statements its certificates instantiate.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem even_of_gauge (es : List Edge) (α : Nat → Bool) (hg : Gauge es α) : EvenClosed es

theorem odd_closed_walk_no_gauge (es : List Edge) (a : Nat) (w : List Step)
    (hon : OnGraph es w) (hw : walkB a a w = true) (hodd : parity w = true) :
    ¬ ∃ α, Gauge es α
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **`Quot.sound`, `propext`** (2): `odd_closed_walk_no_gauge`, `even_of_gauge`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_exchange_sign_index.py`: finite computation, standard library only, independent of the Lean module (see §4.2).
- `tests/test_check_exchange_sign_index.py`: unit tests of the finite-computation script of the same name.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/discrete_gauge_and_topology.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `SignedGraphBalance` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.8.

### 4.2 Negative controls and countermodels

- Two independent code paths (certificate search and the linear-forest graph condition) share only the encoding of graphs; their disagreements are counted (0). For at most 4 sites an exhaustive search over all assignments is a third path (74 graphs, 0 disagreements).
- The script's negative cases: malformed or wrong certificates are refused (6 refused in the recorded run), and a control run is reported (`control_ok`).
- The 177 bipartite and obstructed graphs are the negative control on the condition "bipartite".
- `tests/test_check_exchange_sign_index.py` tests the check script.
- Run recorded while writing this paper (`scripts/check_exchange_sign_index.py`, standard library only): `graphs` 1098, `certificates_verified` 1098, `bipartite_rephasable` 249, `bipartite_obstructed` 177, `nonbipartite_obstructed` 672, `nonbipartite_rephasable` 0, `linear_forest_graphs` 249, `search_vs_linear_forest_disagreements` 0, `brute_force_graphs` 74, `search_vs_brute_force_disagreements` 0, `even_cycles_checked` 330, `smallest_bipartite_obstructed` the 4-site star; result PASS.

### 4.3 DAG edges

Parents (edges into this node):

- `DER-155` (derives; DERIVED): Signed-Graph Balance, n-Cycle Parity and the F2 Triangle Minimum. The finite computation instantiates 2 statements of this module at a stated bound and extends none of them beyond it.
- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
