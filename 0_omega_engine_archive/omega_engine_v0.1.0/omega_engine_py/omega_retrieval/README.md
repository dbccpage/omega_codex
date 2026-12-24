omega_retrieval — bounded context retrieval for an IDE LLM
==========================================================

**Status:** working Python tool. `authority_effect: None`.
**Contract:** `core/06_execution/fsr_retrieval.contract.yaml`, `role: SearchKernel`.

Builds a shard tree over an estate, descends it by **opaque Bloom membership**
under a **global budget**, and returns the reached **frontier**: loci, line
ranges, content digests, and a measured receipt. An IDE agent calls it instead of
loading the whole estate.

---

How an IDE agent uses it
------------------------

Claude Code, Grok, Codex and Antigravity all have a shell, so the interface is a
CLI that prints one JSON object on stdout:

```bash
python -m omega_retrieval estates
python -m omega_retrieval index    --estate skills
python -m omega_retrieval retrieve --estate skills --query "commit push" --budget 6000
```

`retrieve` emits:

```jsonc
{
  "stop_code": "DISCOVERY_OK",   // or UNREACHABLE_LOCUS | CONTEXT_BUDGET_EXCEEDED
                                 //    | STALE_INDEX | ROUTE_INVALID | ...
  "receipt": {
    "estate_root": ".claude/skills",   // the index is BOUND to this root
    "index_snapshot": "826d4b50…",     // content-bound; a file edit moves it
    "descent_path": ["N0","L0"],
    "page_costs": [7,16],
    "pages_opened": 2,                 // MEASURED, not a claimed bound
    "descent_cost_entries": 23,
    "frontier_loci": 16,               // what the descent reached
    "delivered_loci": 10,              // what fit the budget
    "refused_loci": [], "stale_loci": [],
    "tokens_loaded": 3982              // never exceeds budget_tokens
  },
  "payload": [ { "uri": "…", "lines": "1-80", "text": "…" } ]
}
```

In a chat: you ask which skill handles commits; the agent runs `retrieve` against
`--estate skills`, gets ~4k tokens instead of 112 files, and answers from those.

Estates: `library`, `archive`, `published`, `encyclopedia`, `skills`, `agents`,
`code-py`, `code-rs`. File types: `.md`, `.py`, `.rs`.

---

What it deliberately does NOT do
---------------------------------

**It does not rank or score.** `rank_candidates` and `score_candidate` are in
`forbidden_implementation_tokens` of every contract type in the corpus — kernel,
engine, search_kernel, diagnostic — and `search_kernel.contract.yaml` also lists
`candidate_scoring` and `candidate_ranking` under `non_role`.

So the tool decides only **which pages to open**, by opaque membership, and hands
back what it reached. **You judge relevance.** That is what an LLM is for, and it
means the tool cannot claim to have found "the answer" — so it cannot lie about
having found it.

---

Honest limits
-------------

* **Discovery is not `O(log N)` in I/O.** The whole index is parsed per query;
  pages are not fetched independently. The earlier claim to the contrary was
  false and has been removed rather than softened.
* It emits a **subset** of the licensed 18 stop codes (OE-005 §13 + OE-006
  Def 007C.10), not the full alphabet.
* It emits **no `RouteReceipt`** and no evidence-indexed `OutputStatus`.
* It does **not evaluate Def 007C.1** — that needs `J = (P_index, c, m)` and a
  two-sided page-cost bound this tool does not carry. `index` reports structural
  invariants only, and says so.
* **There is no Rust twin, and none is planned** (FSRB sprints 002-006 are
  closed). Nothing here demonstrates cross-language parity.
* The token figure is a `chars/4` heuristic, not a tokenizer.

---

Safety properties (each has a test)
------------------------------------

| Property | Test |
|---|---|
| A locus outside the declared estate root is refused | `test_in_estate_path_is_allowed_but_out_of_estate_is_not` |
| A poisoned index cannot serve another estate's files | `test_poisoned_index_cannot_cross_estates` |
| An empty `content_digest` is a refusal, not a bypass | `test_empty_digest_is_refusal_and_wrong_digest_is_stale` |
| A content edit moves the snapshot | `test_content_edit_moves_the_snapshot` |
| The read budget is a hard bound | `test_read_budget_is_a_hard_bound` |
| The descent budget is global, not per node | `test_global_leaf_budget_caps_the_whole_descent` |
| Only licensed stop codes are emitted | `test_only_licensed_stop_codes_are_emitted` |
| Nothing ranks or scores | `test_no_scoring_or_ranking_function_exists` |

```bash
python -m pytest omega_engine_py/omega_retrieval/tests -q      # 22 passed
python omega_engine_py/omega_retrieval/tests/test_retrieval.py # same, no pytest needed
```

Digests come from `omega_hashes` (BLAKE3, pure-Python backend), domain-separated
in the house style: ASCII tag with the version inside, u64 little-endian lengths,
full width, order-sensitive.
