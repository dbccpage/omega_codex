"""
--- yaml
title: prompt_fitness
file_name: prompt_fitness.py
file_location: ~/anomalon/anomalon_kernel/application/services/prompt_fitness.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Prompt Fitness: continuous survival score for the rewrite loop.

NOT binary (alive/dead). Fitness is a continuum [0.0, 1.0].

A prompt's fitness is determined by:
  1. Its own SBE yield (did the code it generated parse/work?)
  2. Its morphism productivity (how many functions did it produce?)
  3. Its genealogical influence (did downstream prompts succeed?)
  4. Its domain novelty (did it fill a gap that was missing?)
  5. Its social centrality (how many other prompts "like" it?)

The last one is the PageRank insight: a prompt's value is what
OTHER prompts think of it, measured by reuse and composition.
You can't measure fungibility from the prompt alone — you need
the network.

Sovereign Inversion: When anomalon_core (Rust) is available,
composite scoring delegates to Rust's FitnessVector. Python
types remain for backward compatibility and IDE support.

Usage:
  from prompt_fitness import PromptFitnessScorer
  scorer = PromptFitnessScorer()
  scores = scorer.compute_all()
  for fp, score in scores:
      print(f"  {fp}: {score:.3f}")
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import logging

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Sovereign Inversion: Attempt Rust import FIRST
# ---------------------------------------------------------------------------

try:
    from anomalon_kernel.omega_py.prompt_bridge import (
        FitnessVectorBridge as _RustFitnessVectorBridge,
        score_fitness as _rs_score_fitness,
        is_rust_prompt_available,
    )
    _RUST_FITNESS_AVAILABLE = is_rust_prompt_available()
    if _RUST_FITNESS_AVAILABLE:
        logger.debug("Prompt Fitness: Rust fitness scoring available.")
except ImportError:
    _RUST_FITNESS_AVAILABLE = False
    logger.debug("Prompt Fitness: Rust bridge not available. Python-only mode.")



# ── Paths ────────────────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve()
    for _ in range(3):
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
KNOWLEDGE_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge"
# design_rules_document_v000 §§9,11: lambda_registry → .hardened_lambdas/
REGISTRY_FILE = KNOWLEDGE_DIR / ".hardened_lambdas" / "lambda_registry.jsonl"
IMPULSE_QUEUE = KNOWLEDGE_DIR / "impulse_queue.jsonl"
RUN_JOURNAL = KNOWLEDGE_DIR / "impulse_run_journal.jsonl"
# design_rules_document_v000 §13: curator + fitness → .prompt_cache/
PROMPT_CACHE_DIR = KNOWLEDGE_DIR / ".promoted_prompts" / ".prompt_cache"
CURATOR_LOG = PROMPT_CACHE_DIR / "curator_journal.jsonl"
GENEALOGY_FILE = KNOWLEDGE_DIR / "prompt_genealogy.json"
FITNESS_FILE = PROMPT_CACHE_DIR / "prompt_fitness.jsonl"


# ── Fitness Components ───────────────────────────────────────────

@dataclass
class FitnessVector:
    """The full fitness breakdown — a point in fitness space, not a boolean.
    
    Every component is [0.0, 1.0]. The aggregate is their weighted combination.
    There is no threshold. There is no survive/die. There is only the continuum.
    """
    fingerprint: str
    domain: str = "unknown"
    subdomain: str = "unknown"
    prompt_text: str = ""
    
    # Component scores [0.0 - 1.0]
    sbe_yield: float = 0.0         # Did the code it generated parse/work?
    morphism_productivity: float = 0.0  # How many morphisms per generation?
    quality_score: float = 0.0     # Diamond Press quality rating
    domain_novelty: float = 0.0    # Did it fill a missing gap?
    genealogical_influence: float = 0.0  # Do downstream prompts succeed?
    social_centrality: float = 0.0      # PageRank: how central in the network?
    
    # Metadata
    generation_count: int = 0      # How many times has this prompt been used?
    success_count: int = 0         # How many times did it produce surviving code?
    descendant_count: int = 0      # How many prompts were spawned from its domain?
    morphism_total: int = 0        # Total morphisms across all uses
    
    # The aggregate — the number that matters
    fitness: float = 0.0
    
    # Weights (the geometry of fitness)
    _weights: dict[str, float] = field(default_factory=lambda: {
        "sbe_yield": 0.20,
        "morphism_productivity": 0.15,
        "quality_score": 0.15,
        "domain_novelty": 0.20,
        "genealogical_influence": 0.15,
        "social_centrality": 0.15,
    })
    
    def compute_aggregate(self) -> float:
        """Weighted combination. Returns [0.0, 1.0]."""
        total = 0.0
        for component, weight in self._weights.items():
            total += getattr(self, component, 0.0) * weight
        self.fitness = round(min(max(total, 0.0), 1.0), 4)
        return self.fitness
    
    def to_dict(self) -> dict:
        return {
            "fingerprint": self.fingerprint,
            "domain": self.domain,
            "subdomain": self.subdomain,
            "fitness": self.fitness,
            "sbe_yield": self.sbe_yield,
            "morphism_productivity": self.morphism_productivity,
            "quality_score": self.quality_score,
            "domain_novelty": self.domain_novelty,
            "genealogical_influence": self.genealogical_influence,
            "social_centrality": self.social_centrality,
            "generation_count": self.generation_count,
            "success_count": self.success_count,
            "descendant_count": self.descendant_count,
            "morphism_total": self.morphism_total,
            "computed_at": datetime.now(timezone.utc).isoformat(),
        }

    def rust_composite_score(self) -> float:
        """Compute composite via Rust FitnessVector when available.

        Falls back to Python compute_aggregate() if Rust is not loaded.
        This DOES NOT mutate self.fitness — it only returns the score.
        """
        if _RUST_FITNESS_AVAILABLE:
            rust_json = json.dumps({
                "sbe_yield": self.sbe_yield,
                "quality": self.quality_score,
                "epistemic_value": self.genealogical_influence,
                "domain_novelty": self.domain_novelty,
                "pagerank_centrality": self.social_centrality,
                "trap_trigger_rate": 0.0,
                "conceptual_loop_count": 0,
            })
            return _rs_score_fitness(rust_json)
        return self.compute_aggregate()

    def to_rust_bridge(self) -> Any:
        """Convert to a FitnessVectorBridge (Rust-backed when available)."""
        if _RUST_FITNESS_AVAILABLE:
            rust_json = json.dumps({
                "sbe_yield": self.sbe_yield,
                "quality": self.quality_score,
                "epistemic_value": self.genealogical_influence,
                "domain_novelty": self.domain_novelty,
                "pagerank_centrality": self.social_centrality,
                "trap_trigger_rate": 0.0,
                "conceptual_loop_count": 0,
            })
            return _RustFitnessVectorBridge(from_json=rust_json)
        return None



# ── PageRank for Prompts ─────────────────────────────────────────

def compute_pagerank(
    adjacency: dict[str, list[str]],
    damping: float = 0.85,
    iterations: int = 50,
) -> dict[str, float]:
    """PageRank on the prompt genealogy graph.
    
    Adjacency: fingerprint → [fingerprints it influenced/spawned].
    A prompt "links to" another if they share a domain and the second
    was generated after the first succeeded.
    
    The social construct: a prompt's value comes from the network,
    not from itself. You can't measure fungibility in isolation.
    """
    nodes = set(adjacency.keys())
    for targets in adjacency.values():
        nodes.update(targets)
    
    n = len(nodes)
    if n == 0:
        return {}
    
    # Initialize uniform
    scores: dict[str, float] = {node: 1.0 / n for node in nodes}
    
    # Build reverse adjacency (who points to me?)
    reverse: dict[str, list[str]] = {node: [] for node in nodes}
    out_degree: dict[str, int] = {node: 0 for node in nodes}
    
    for source, targets in adjacency.items():
        out_degree[source] = len(targets)
        for target in targets:
            if target in reverse:
                reverse[target].append(source)
    
    # Power iteration
    for _ in range(iterations):
        new_scores: dict[str, float] = {}
        for node in nodes:
            rank_sum = sum(
                scores[src] / max(out_degree[src], 1)
                for src in reverse[node]
            )
            new_scores[node] = (1 - damping) / n + damping * rank_sum
        scores = new_scores
    
    # Normalize to [0, 1]
    max_score = max(scores.values()) if scores else 1.0
    if max_score > 0:
        scores = {k: v / max_score for k, v in scores.items()}
    
    return scores


# ── The Scorer ───────────────────────────────────────────────────

class PromptFitnessScorer:
    """Computes continuous fitness scores for all prompts in the system.
    
    Reads from:
      - impulse_queue.jsonl (prompt metadata)
      - impulse_run_journal.jsonl (execution outcomes)
      - curator_journal.jsonl (curation verdicts)
      - lambda_registry.jsonl (surviving morphisms)
    
    Outputs:
      - prompt_fitness.jsonl (fitness vectors for all prompts)
    """
    
    def __init__(self):
        self.queue_entries: list[dict] = []
        self.run_results: list[dict] = []
        self.curator_verdicts: list[dict] = []
        self.registry_entries: list[dict] = []
        self._load_all()
    
    def _load_jsonl(self, path: Path) -> list[dict]:
        """Load a JSONL file."""
        if not path.is_file():
            return []
        entries = []
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                try:
                    entries.append(json.loads(line))
                except json.JSONDecodeError:
                    continue
        return entries
    
    def _load_all(self):
        """Load all data sources."""
        self.queue_entries = self._load_jsonl(IMPULSE_QUEUE)
        self.run_results = self._load_jsonl(RUN_JOURNAL)
        self.curator_verdicts = self._load_jsonl(CURATOR_LOG)
        self.registry_entries = self._load_jsonl(REGISTRY_FILE)
    
    def compute_all(self) -> list[FitnessVector]:
        """Compute fitness for every prompt in the queue."""
        # Build lookup tables
        results_by_label: dict[str, dict] = {}
        for run in self.run_results:
            for result in run.get("results", []):
                label = result.get("label", "")
                if label:
                    results_by_label[label] = result
        
        # Map domains to their prompt count (for novelty scoring)
        domain_prompt_count: dict[str, int] = {}
        for entry in self.queue_entries:
            d = entry.get("domain", "unknown")
            domain_prompt_count[d] = domain_prompt_count.get(d, 0) + 1
        
        # Registry morphisms by domain
        registry_morphisms_by_domain: dict[str, int] = {}
        for entry in self.registry_entries:
            d = entry.get("domain", "unknown")
            registry_morphisms_by_domain[d] = (
                registry_morphisms_by_domain.get(d, 0) + entry.get("morphism_count", 1)
            )
        
        # Curator verdicts by filename
        verdict_by_file: dict[str, dict] = {}
        for journal in self.curator_verdicts:
            for verdict in journal.get("verdicts", []):
                fname = verdict.get("file_name", "")
                if fname:
                    verdict_by_file[fname] = verdict
        
        # Build adjacency for PageRank
        # Prompts in same domain that succeeded → they "link" to each other
        domain_to_fps: dict[str, list[str]] = {}
        for entry in self.queue_entries:
            d = entry.get("domain", "unknown")
            fp = entry.get("fingerprint", "")
            if fp:
                domain_to_fps.setdefault(d, []).append(fp)
        
        adjacency: dict[str, list[str]] = {}
        for entry in self.queue_entries:
            fp = entry.get("fingerprint", "")
            domain = entry.get("domain", "unknown")
            if not fp:
                continue
            # A completed prompt "links to" all other prompts in same domain
            # (it proved the domain is tractable, encouraging others)
            if entry.get("status") == "completed":
                peers = [p for p in domain_to_fps.get(domain, []) if p != fp]
                adjacency[fp] = peers
            else:
                adjacency[fp] = []
        
        # Compute PageRank
        pagerank = compute_pagerank(adjacency)
        
        # Build fitness vectors
        vectors = []
        for entry in self.queue_entries:
            fp = entry.get("fingerprint", "")
            if not fp:
                continue
            
            domain = entry.get("domain", "unknown")
            subdomain = entry.get("subdomain", "unknown")
            status = entry.get("status", "pending")
            
            # Construct label to look up results
            label_prefix = f"{domain}_{subdomain}_{fp[:8]}"
            result = results_by_label.get(label_prefix, {})
            
            vec = FitnessVector(
                fingerprint=fp,
                domain=domain,
                subdomain=subdomain,
                prompt_text=entry.get("prompt", "")[:200],
            )
            
            # 1. SBE yield
            if status == "completed":
                # Look up curator verdict for this lambda
                possible_file = f"{label_prefix}.py"
                verdict = verdict_by_file.get(possible_file, {})
                sbe = verdict.get("sbe_score", result.get("quality", 0.0))
                vec.sbe_yield = min(sbe, 1.0)
                vec.generation_count = 1
                vec.success_count = 1
            elif status == "failed":
                vec.sbe_yield = 0.0
                vec.generation_count = 1
                vec.success_count = 0
            # pending: stays at 0
            
            # 2. Morphism productivity (sigmoid of count)
            possible_file = f"{label_prefix}.py"
            verdict = verdict_by_file.get(possible_file, {})
            morph_count = verdict.get("morphism_count", 0)
            vec.morphism_total = morph_count
            # Sigmoid: 0 morphisms → 0.0, 5 → 0.73, 10 → 0.91, 20 → 0.98
            vec.morphism_productivity = 1.0 / (1.0 + math.exp(-0.3 * (morph_count - 3)))
            
            # 3. Quality score
            vec.quality_score = result.get("quality", 0.0) if result else 0.0
            
            # 4. Domain novelty (inverse of domain saturation)
            domain_count = domain_prompt_count.get(domain, 1)
            registry_count = registry_morphisms_by_domain.get(domain, 0)
            # Novel = few registry entries in this domain
            vec.domain_novelty = 1.0 / (1.0 + 0.1 * registry_count)
            
            # 5. Genealogical influence (how many descendants in same domain succeeded?)
            domain_fps = domain_to_fps.get(domain, [])
            domain_successes = sum(
                1 for e in self.queue_entries
                if e.get("domain") == domain and e.get("status") == "completed"
            )
            vec.descendant_count = len(domain_fps) - 1
            vec.genealogical_influence = min(domain_successes / max(len(domain_fps), 1), 1.0)
            
            # 6. Social centrality (PageRank)
            vec.social_centrality = pagerank.get(fp, 0.0)
            
            # Compute aggregate
            vec.compute_aggregate()
            vectors.append(vec)
        
        # Sort by fitness (highest first)
        vectors.sort(key=lambda v: v.fitness, reverse=True)
        return vectors
    
    def save(self, vectors: list[FitnessVector]):
        """Save fitness vectors to JSONL."""
        FITNESS_FILE.parent.mkdir(parents=True, exist_ok=True)
        with open(FITNESS_FILE, "w", encoding="utf-8") as f:
            for vec in vectors:
                f.write(json.dumps(vec.to_dict()) + "\n")
    
    def report(self, vectors: list[FitnessVector]) -> str:
        """Generate a human-readable fitness report."""
        lines = ["=== Prompt Fitness Report ===", ""]
        
        if not vectors:
            lines.append("No prompts scored yet.")
            return "\n".join(lines)
        
        # Summary stats
        avg_fitness = sum(v.fitness for v in vectors) / len(vectors)
        max_fitness = max(v.fitness for v in vectors)
        min_fitness = min(v.fitness for v in vectors)
        
        lines.append(f"Total prompts: {len(vectors)}")
        lines.append(f"Fitness range: [{min_fitness:.3f}, {max_fitness:.3f}]")
        lines.append(f"Average fitness: {avg_fitness:.3f}")
        lines.append("")
        
        # Domain breakdown
        domain_fitnesses: dict[str, list[float]] = {}
        for v in vectors:
            domain_fitnesses.setdefault(v.domain, []).append(v.fitness)
        
        lines.append("Domain fitness:")
        for domain, fitnesses in sorted(domain_fitnesses.items()):
            avg = sum(fitnesses) / len(fitnesses)
            lines.append(f"  {domain}: {avg:.3f} (n={len(fitnesses)})")
        lines.append("")
        
        # Top 10
        lines.append("Top 10 prompts:")
        for v in vectors[:10]:
            lines.append(
                f"  [{v.fitness:.3f}] {v.domain}/{v.subdomain} "
                f"(SBE={v.sbe_yield:.2f} MOR={v.morphism_total} "
                f"PR={v.social_centrality:.2f})"
            )
        
        # Bottom 5 (the ones that need help, not death)
        if len(vectors) > 5:
            lines.append("")
            lines.append("Bottom 5 (need refinement, not composting):")
            for v in vectors[-5:]:
                lines.append(
                    f"  [{v.fitness:.3f}] {v.domain}/{v.subdomain} "
                    f"(SBE={v.sbe_yield:.2f} MOR={v.morphism_total})"
                )
        
        return "\n".join(lines)


# ── CLI ──────────────────────────────────────────────────────────

def main():
    import argparse
    parser = argparse.ArgumentParser(description="Prompt Fitness: continuous survival scoring")
    parser.add_argument("--save", action="store_true", help="Save fitness vectors to file")
    args = parser.parse_args()
    
    scorer = PromptFitnessScorer()
    vectors = scorer.compute_all()
    
    print(scorer.report(vectors))
    
    if args.save:
        scorer.save(vectors)
        print(f"\nSaved {len(vectors)} vectors to {FITNESS_FILE}")


if __name__ == "__main__":
    main()
