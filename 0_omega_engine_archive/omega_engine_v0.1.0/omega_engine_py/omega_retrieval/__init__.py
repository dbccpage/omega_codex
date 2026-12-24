"""
---
packet_type: python_tool_packet
authority_effect: None
module_name: "omega_retrieval"
primary_function: "opaque_frontier_retrieval"
contract: "core/06_execution/fsr_retrieval.contract.yaml"
role: "SearchKernel"
---
omega_retrieval — bounded context retrieval over an Anomalon estate.

WHAT IT DOES. Builds a shard tree over an estate, descends it by opaque Bloom
membership under a global budget, and returns the reached FRONTIER: loci, line
ranges, content digests, and a measured receipt. An IDE agent calls it instead of
loading the whole estate.

WHAT IT DOES NOT DO -- and this is a contract requirement, not modesty.
`rank_candidates` and `score_candidate` appear in `forbidden_implementation_tokens`
of every contract type in the corpus (kernel, engine, search_kernel, diagnostic).
`search_kernel.contract.yaml` also lists `candidate_scoring` and
`candidate_ranking` in `non_role`. So this package returns what the descent
reached and lets the CALLER judge relevance. Ranking is what an LLM is for.

HOW AN IDE AGENT USES IT (Claude Code / Grok / Codex / Antigravity):

    python -m omega_retrieval estates
    python -m omega_retrieval index    --estate skills
    python -m omega_retrieval retrieve --estate skills --query "commit push" --budget 6000

`retrieve` prints ONE JSON object: {stop_code, receipt, payload}. The agent loads
`payload` into context and reads the receipt to see what the descent reached, what
was refused or stale, and whether the budget truncated anything.

HONEST LIMITS.
  * Discovery is NOT O(log N) in I/O: the whole index is parsed per query. Pages
    are not fetched independently.
  * It emits a SUBSET of the licensed 18 stop codes, not the full alphabet.
  * It emits no RouteReceipt and no evidence-indexed OutputStatus.
  * There is no Rust twin; nothing here proves cross-language parity.
"""

from __future__ import annotations

__all__ = ["estate", "tree", "descent", "digest", "receipt", "retrieve"]
