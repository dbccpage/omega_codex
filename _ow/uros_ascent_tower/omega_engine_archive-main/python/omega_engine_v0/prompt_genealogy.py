"""
--- yaml
title: prompt_genealogy
file_name: prompt_genealogy.py
file_location: anomalon_kernel/application/engines/python/prompt_genealogy.py
status: Liquid
invariance_level: Tier 6
logic_system: Epistemics / Information Theory
substrate: Python 3.11+
description: |
  Prompt Genealogy Tracker: Persistent tracking of prompt effectiveness and learning.

  Tracks:
  1. Problem metadata (OMEGA geometry, categorical signature)
  2. Generated prompts (tier level, content, strategy)
  3. LLM outcomes (solution quality, time, resources)
  4. Effectiveness scores (prompt effectiveness per tier)
  5. Patterns discovered (what works for high-coherence problems?)

  Stores in: anomalon_kernel/.intelligence/prompt_genealogy.json

  Used by: meta-loop for recursive prompt optimization
---
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Optional

from anomalon_kernel.domain.primitives.result import Err, Ok, Result
from anomalon_kernel.infrastructure.logging import get_logger

from .categorical_router import CategoricalOp, CategoricalSignature, OmegaGeometry

logger = get_logger(__name__)


# ---------------------------------------------------------------------------
# Sovereign Inversion: Attempt Rust Prompt Bridge import
# ---------------------------------------------------------------------------

try:
    from .prompt_bridge import (
        PromptForgeBridge,
        PromptGenealogyBridge,
        PromptMorphismBridge,
        is_rust_prompt_available,
    )
    _RUST_BRIDGE_AVAILABLE = is_rust_prompt_available()
    if _RUST_BRIDGE_AVAILABLE:
        logger.debug("Prompt Genealogy: Rust forge bridge available.")
except ImportError:
    _RUST_BRIDGE_AVAILABLE = False
    logger.debug("Prompt Genealogy: Rust bridge not available. Python-only mode.")

# Module-level forge instance (lazy, created on first use)
_forge_instance: "PromptForgeBridge | None" = None
_genealogy_bridge: "PromptGenealogyBridge | None" = None


def _get_forge() -> "PromptForgeBridge | None":
    """Get or create the module-level PromptForge bridge."""
    global _forge_instance
    if not _RUST_BRIDGE_AVAILABLE:
        return None
    if _forge_instance is None:
        _forge_instance = PromptForgeBridge()
        logger.debug("Prompt Genealogy: PromptForge bridge initialized.")
    return _forge_instance


def _get_genealogy_bridge(store_path: str = "") -> "PromptGenealogyBridge | None":
    """Get or create the module-level PromptGenealogy bridge."""
    global _genealogy_bridge
    if not _RUST_BRIDGE_AVAILABLE:
        return None
    if _genealogy_bridge is None:
        _genealogy_bridge = PromptGenealogyBridge(store_path)
        logger.debug("Prompt Genealogy: PromptGenealogy bridge initialized.")
    return _genealogy_bridge



# ---------------------------------------------------------------------------
# Genealogy Data Models
# ---------------------------------------------------------------------------

@dataclass
class GeneratedPrompt:
    """A single prompt generated for a problem."""
    tier: int  # 0-2 (Tier 0 = crystallized anchors, etc.)
    content: str
    strategy: str  # e.g., "kernel-anchored", "coherence-stratified", "meta-recursive"
    length: int  # Character count
    created_at: str = field(default_factory=lambda: datetime.utcnow().isoformat())

    def to_dict(self) -> dict:
        return asdict(self)


# ---------------------------------------------------------------------------
# Morphism-Level DAG (Genealogy DAG)
# ---------------------------------------------------------------------------

@dataclass
class MorphismNode:
    """A single morphism in the genealogy DAG.

    Each morphism has a parent (except seeds) and zero or more children.
    The generation field tracks distance from seed (generation 0).
    """
    morphism_id: str
    parent_id: Optional[str]  # None for seed morphisms
    children: list[str] = field(default_factory=list)
    generation: int = 0
    content_hash: str = ""  # Hash of prompt content for deduplication
    verdict: str = "pending"  # Diamond/Coal/Goo/pending
    fitness_score: float = 0.0
    created_at: str = field(default_factory=lambda: datetime.utcnow().isoformat())
    frozen: bool = False  # True if morphism has converged

    def to_dict(self) -> dict:
        return asdict(self)

    @staticmethod
    def from_dict(d: dict) -> "MorphismNode":
        return MorphismNode(
            morphism_id=d["morphism_id"],
            parent_id=d.get("parent_id"),
            children=d.get("children", []),
            generation=d.get("generation", 0),
            content_hash=d.get("content_hash", ""),
            verdict=d.get("verdict", "pending"),
            fitness_score=d.get("fitness_score", 0.0),
            created_at=d.get("created_at", ""),
            frozen=d.get("frozen", False),
        )


class MorphismGenealogy:
    """Genealogy DAG for morphism evolution.

    Tracks parent-child relationships between morphisms.
    Enables ancestor/descendant queries for tracing lineage.

    Storage: JSONL file in .intelligence/.knowledge/morphism_dag.jsonl
    """

    def __init__(self, store_path: Optional[Path] = None):
        if store_path is None:
            store_path = (
                Path(__file__).parent.parent.parent /
                ".intelligence" / ".knowledge" / "morphism_dag.jsonl"
            )
        self.store_path = Path(store_path)
        self._nodes: dict[str, MorphismNode] = {}
        self._load()

    def _load(self) -> None:
        """Load DAG from JSONL file."""
        self.store_path.parent.mkdir(parents=True, exist_ok=True)
        if not self.store_path.exists():
            self.store_path.write_text("")
            return

        for line in self.store_path.read_text().strip().split("\n"):
            if not line:
                continue
            try:
                d = json.loads(line)
                node = MorphismNode.from_dict(d)
                self._nodes[node.morphism_id] = node
            except json.JSONDecodeError:
                continue

    def _save_node(self, node: MorphismNode) -> None:
        """Append a node to the JSONL file."""
        with open(self.store_path, "a") as f:
            f.write(json.dumps(node.to_dict()) + "\n")

    def register_seed(self, morphism_id: str, content_hash: str = "") -> MorphismNode:
        """Register a seed morphism (generation 0, no parent)."""
        if morphism_id in self._nodes:
            return self._nodes[morphism_id]

        node = MorphismNode(
            morphism_id=morphism_id,
            parent_id=None,
            generation=0,
            content_hash=content_hash,
        )
        self._nodes[morphism_id] = node
        self._save_node(node)
        logger.debug("morphism_dag_seed_registered", morphism_id=morphism_id)
        return node

    def register_child(
        self,
        child_id: str,
        parent_id: str,
        content_hash: str = "",
    ) -> Result[MorphismNode]:
        """Register a child morphism derived from a parent."""
        if child_id in self._nodes:
            return Ok(self._nodes[child_id])

        if parent_id not in self._nodes:
            return Err(f"Parent morphism not found: {parent_id}")

        parent = self._nodes[parent_id]
        child = MorphismNode(
            morphism_id=child_id,
            parent_id=parent_id,
            generation=parent.generation + 1,
            content_hash=content_hash,
        )

        # Update parent's children list
        if child_id not in parent.children:
            parent.children.append(child_id)

        self._nodes[child_id] = child
        self._save_node(child)
        logger.debug(
            "morphism_dag_child_registered",
            child_id=child_id,
            parent_id=parent_id,
            generation=child.generation,
        )
        return Ok(child)

    def get(self, morphism_id: str) -> Optional[MorphismNode]:
        """Get a morphism by ID."""
        return self._nodes.get(morphism_id)

    def ancestor_of(self, morphism_id: str) -> list[str]:
        """Get all ancestors of a morphism (from immediate parent to seed).

        Returns list of morphism IDs in order: [parent, grandparent, ..., seed]
        """
        ancestors = []
        current_id = morphism_id

        while True:
            node = self._nodes.get(current_id)
            if node is None or node.parent_id is None:
                break
            ancestors.append(node.parent_id)
            current_id = node.parent_id

        return ancestors

    def descendants_of(self, morphism_id: str) -> list[str]:
        """Get all descendants of a morphism (BFS traversal).

        Returns list of morphism IDs in breadth-first order.
        """
        if morphism_id not in self._nodes:
            return []

        descendants = []
        queue = [morphism_id]

        while queue:
            current_id = queue.pop(0)
            node = self._nodes.get(current_id)
            if node is None:
                continue

            for child_id in node.children:
                descendants.append(child_id)
                queue.append(child_id)

        return descendants

    def lineage_to_root(self, morphism_id: str) -> list[MorphismNode]:
        """Get full lineage from morphism to seed (inclusive).

        Returns list of MorphismNode objects: [self, parent, grandparent, ..., seed]
        """
        lineage = []
        current_id: Optional[str] = morphism_id

        while current_id is not None:
            node = self._nodes.get(current_id)
            if node is None:
                break
            lineage.append(node)
            current_id = node.parent_id

        return lineage

    def generation_depth(self, morphism_id: str) -> int:
        """Get the generation depth of a morphism (0 = seed)."""
        node = self._nodes.get(morphism_id)
        return node.generation if node else -1

    def seeds(self) -> list[MorphismNode]:
        """Get all seed morphisms (generation 0)."""
        return [n for n in self._nodes.values() if n.generation == 0]

    def alive(self) -> list[MorphismNode]:
        """Get all non-frozen morphisms."""
        return [n for n in self._nodes.values() if not n.frozen]

    def update_verdict(self, morphism_id: str, verdict: str, fitness: float) -> None:
        """Update a morphism's verdict and fitness score."""
        node = self._nodes.get(morphism_id)
        if node:
            node.verdict = verdict
            node.fitness_score = fitness

    def freeze(self, morphism_id: str) -> None:
        """Mark a morphism as frozen (converged, no more evolution)."""
        node = self._nodes.get(morphism_id)
        if node:
            node.frozen = True

    def stats(self) -> dict:
        """Get DAG statistics."""
        total = len(self._nodes)
        seeds = len([n for n in self._nodes.values() if n.generation == 0])
        max_gen = max((n.generation for n in self._nodes.values()), default=0)
        frozen = len([n for n in self._nodes.values() if n.frozen])
        by_verdict = {}
        for n in self._nodes.values():
            by_verdict[n.verdict] = by_verdict.get(n.verdict, 0) + 1

        return {
            "total_morphisms": total,
            "seeds": seeds,
            "max_generation": max_gen,
            "frozen": frozen,
            "by_verdict": by_verdict,
        }


@dataclass
class LLMOutcome:
    """Result of LLM execution on generated prompts."""
    solution_quality: str  # "high", "medium", "low", "failed"
    time_seconds: float
    tokens_used: int
    primitives_used: list[str] = field(default_factory=list)
    confidence: float = 0.5
    notes: str = ""
    timestamp: str = field(default_factory=lambda: datetime.utcnow().isoformat())

    def to_dict(self) -> dict:
        return asdict(self)


@dataclass
class PromptEffectiveness:
    """Aggregate effectiveness metrics for a prompt."""
    total_uses: int = 0
    successful_uses: int = 0
    average_quality: float = 0.5
    average_time: float = 0.0
    confidence_interval: tuple[float, float] = (0.0, 1.0)

    def success_rate(self) -> float:
        if self.total_uses == 0:
            return 0.0
        return self.successful_uses / self.total_uses

    def to_dict(self) -> dict:
        return {
            "total_uses": self.total_uses,
            "successful_uses": self.successful_uses,
            "success_rate": self.success_rate(),
            "average_quality": self.average_quality,
            "average_time": self.average_time,
            "confidence_interval": self.confidence_interval,
        }


@dataclass
class PromptGenealogy:
    """Complete genealogy for a single problem."""
    problem_id: str
    title: str
    omega_geometry: dict  # Serialized OmegaGeometry
    categorical_signature: dict  # Serialized CategoricalSignature
    generated_prompts: list[GeneratedPrompt] = field(default_factory=list)
    llm_outcomes: list[LLMOutcome] = field(default_factory=list)
    effectiveness_by_tier: dict[int, PromptEffectiveness] = field(
        default_factory=dict
    )
    patterns_discovered: list[str] = field(default_factory=list)
    created_at: str = field(
        default_factory=lambda: datetime.utcnow().isoformat()
    )
    updated_at: str = field(
        default_factory=lambda: datetime.utcnow().isoformat()
    )

    def to_dict(self) -> dict:
        return {
            "problem_id": self.problem_id,
            "title": self.title,
            "omega_geometry": self.omega_geometry,
            "categorical_signature": self.categorical_signature,
            "generated_prompts": [p.to_dict() for p in self.generated_prompts],
            "llm_outcomes": [o.to_dict() for o in self.llm_outcomes],
            "effectiveness_by_tier": {
                k: v.to_dict() for k, v in self.effectiveness_by_tier.items()
            },
            "patterns_discovered": self.patterns_discovered,
            "created_at": self.created_at,
            "updated_at": self.updated_at,
        }

    @staticmethod
    def from_dict(d: dict) -> PromptGenealogy:
        """Deserialize from dict."""
        gen = PromptGenealogy(
            problem_id=d["problem_id"],
            title=d["title"],
            omega_geometry=d.get("omega_geometry", {}),
            categorical_signature=d.get("categorical_signature", {}),
            created_at=d.get("created_at", datetime.utcnow().isoformat()),
            updated_at=d.get("updated_at", datetime.utcnow().isoformat()),
        )

        # Reconstruct prompts
        for p_dict in d.get("generated_prompts", []):
            gen.generated_prompts.append(GeneratedPrompt(
                tier=p_dict["tier"],
                content=p_dict["content"],
                strategy=p_dict["strategy"],
                length=p_dict["length"],
                created_at=p_dict.get("created_at", ""),
            ))

        # Reconstruct outcomes
        for o_dict in d.get("llm_outcomes", []):
            gen.llm_outcomes.append(LLMOutcome(
                solution_quality=o_dict["solution_quality"],
                time_seconds=o_dict["time_seconds"],
                tokens_used=o_dict["tokens_used"],
                primitives_used=o_dict.get("primitives_used", []),
                confidence=o_dict.get("confidence", 0.5),
                notes=o_dict.get("notes", ""),
                timestamp=o_dict.get("timestamp", ""),
            ))

        # Reconstruct effectiveness
        for tier_str, eff_dict in d.get("effectiveness_by_tier", {}).items():
            tier = int(tier_str)
            gen.effectiveness_by_tier[tier] = PromptEffectiveness(
                total_uses=eff_dict["total_uses"],
                successful_uses=eff_dict["successful_uses"],
                average_quality=eff_dict["average_quality"],
                average_time=eff_dict["average_time"],
            )

        gen.patterns_discovered = d.get("patterns_discovered", [])

        return gen


# ---------------------------------------------------------------------------
# Genealogy Store (persistent storage)
# ---------------------------------------------------------------------------

class PromptGenealogiesStore:
    """Persistent storage for prompt genealogies."""

    def __init__(self, store_path: Optional[Path] = None):
        if store_path is None:
            store_path = (
                Path(__file__).parent.parent.parent /
                ".intelligence" / ".knowledge" / "prompt_genealogy.json"
            )
        self.store_path = Path(store_path)
        self._ensure_store_exists()

    def _ensure_store_exists(self):
        """Create store file if it doesn't exist."""
        self.store_path.parent.mkdir(parents=True, exist_ok=True)
        if not self.store_path.exists():
            self.store_path.write_text(
                json.dumps(
                    {"version": "1.0", "entries": {}},
                    indent=2,
                )
            )

    def load_genealogy(self, problem_id: str) -> Result[PromptGenealogy]:
        """Load genealogy for a problem."""
        try:
            data = json.loads(self.store_path.read_text())
            if problem_id not in data.get("entries", {}):
                return Err(f"Genealogy not found for problem: {problem_id}")
            return Ok(PromptGenealogy.from_dict(data["entries"][problem_id]))
        except Exception as e:
            logger.exception(f"Failed to load genealogy for {problem_id}")
            return Err(str(e))

    def save_genealogy(self, genealogy: PromptGenealogy) -> Result[None]:
        """Save genealogy for a problem."""
        try:
            data = json.loads(self.store_path.read_text())
            data["entries"][genealogy.problem_id] = genealogy.to_dict()
            data["entries"][genealogy.problem_id]["updated_at"] = (
                datetime.utcnow().isoformat()
            )
            self.store_path.write_text(json.dumps(data, indent=2))
            return Ok(None)
        except Exception as e:
            logger.exception(f"Failed to save genealogy for {genealogy.problem_id}")
            return Err(str(e))

    def list_genealogies(self) -> Result[list[str]]:
        """List all problem IDs in the store."""
        try:
            data = json.loads(self.store_path.read_text())
            return Ok(list(data.get("entries", {}).keys()))
        except Exception as e:
            logger.exception("Failed to list genealogies")
            return Err(str(e))

    def query_by_effectiveness(
        self, min_success_rate: float = 0.8
    ) -> Result[list[tuple[str, float]]]:
        """
        Query all genealogies and return those with
        effectiveness > threshold, sorted by effectiveness.

        Returns list of (problem_id, effectiveness_score) tuples.
        """
        try:
            problem_ids = self.list_genealogies().unwrap_or([])
            results = []

            for pid in problem_ids:
                gen_result = self.load_genealogy(pid)
                if gen_result.is_err:
                    continue

                gen = gen_result.unwrap()
                # Compute overall effectiveness
                if gen.effectiveness_by_tier:
                    avg_success = sum(
                        e.success_rate()
                        for e in gen.effectiveness_by_tier.values()
                    ) / len(gen.effectiveness_by_tier)
                else:
                    avg_success = 0.0

                if avg_success >= min_success_rate:
                    results.append((pid, avg_success))

            results.sort(key=lambda x: x[1], reverse=True)
            return Ok(results)

        except Exception as e:
            logger.exception("Failed to query genealogies by effectiveness")
            return Err(str(e))


# ---------------------------------------------------------------------------
# Update Logic (record new outcomes)
# ---------------------------------------------------------------------------

def record_prompt_generation(
    store: PromptGenealogiesStore,
    problem_id: str,
    title: str,
    omega_geometry: OmegaGeometry,
    categorical_signature: CategoricalSignature,
    tier: int,
    prompt_content: str,
    strategy: str,
) -> Result[PromptGenealogy]:
    """
    Record that a new prompt was generated for a problem.

    Creates a new genealogy if one doesn't exist.
    """
    try:
        # Load existing or create new
        gen_result = store.load_genealogy(problem_id)
        if gen_result.is_ok:
            gen = gen_result.unwrap()
        else:
            gen = PromptGenealogy(
                problem_id=problem_id,
                title=title,
                omega_geometry={
                    "morphism_type": omega_geometry.morphism_type,
                    "prompt_class": omega_geometry.prompt_class,
                    "entropy": omega_geometry.entropy,
                    "coherence": omega_geometry.coherence,
                    "decidability": omega_geometry.decidability,
                    "cost": omega_geometry.cost,
                    "novelty": omega_geometry.novelty,
                    "intent_clarity": omega_geometry.intent_clarity,
                    "hostility": omega_geometry.hostility,
                },
                categorical_signature=categorical_signature.to_dict(),
            )

        # Record the new prompt
        gen.generated_prompts.append(GeneratedPrompt(
            tier=tier,
            content=prompt_content,
            strategy=strategy,
            length=len(prompt_content),
        ))

        # Save
        save_result = store.save_genealogy(gen)
        if save_result.is_err:
            return save_result

        # --- Sovereign Inversion: Forward to Rust Genealogy ---
        bridge = _get_genealogy_bridge(str(store.store_path))
        if bridge is not None:
             try:
                 bridge.record_generation(problem_id, prompt_content, strategy)
             except Exception as bridge_err:
                 logger.debug("genealogy_forwarding_failed", error=str(bridge_err))

        return Ok(gen)

    except Exception as e:
        logger.exception(f"Failed to record prompt generation for {problem_id}")
        return Err(str(e))


def record_llm_outcome(
    store: PromptGenealogiesStore,
    problem_id: str,
    outcome: LLMOutcome,
) -> Result[PromptGenealogy]:
    """Record the outcome of an LLM execution.

    Sovereign Inversion: When Rust bridge is available, outcomes are
    also forwarded to PromptForge.observe_outcome() to trigger
    rewrite evolution. The Python genealogy store remains the
    source of truth for persistence.
    """
    try:
        gen_result = store.load_genealogy(problem_id)
        if gen_result.is_err:
            return gen_result

        gen = gen_result.unwrap()
        gen.llm_outcomes.append(outcome)

        # Update effectiveness metrics
        # Assume the most recent prompt (last generated) was used
        if gen.generated_prompts:
            most_recent_tier = gen.generated_prompts[-1].tier

            if most_recent_tier not in gen.effectiveness_by_tier:
                gen.effectiveness_by_tier[most_recent_tier] = PromptEffectiveness()

            eff = gen.effectiveness_by_tier[most_recent_tier]
            eff.total_uses += 1

            # Map solution_quality to success
            if outcome.solution_quality in ["high", "medium"]:
                eff.successful_uses += 1

            # Update averages
            total_uses = eff.total_uses
            prev_avg_quality = eff.average_quality
            prev_avg_time = eff.average_time

            quality_score = {
                "high": 1.0, "medium": 0.5, "low": 0.2, "failed": 0.0
            }.get(outcome.solution_quality, 0.0)

            eff.average_quality = (
                (prev_avg_quality * (total_uses - 1) + quality_score) / total_uses
            )
            eff.average_time = (
                (prev_avg_time * (total_uses - 1) + outcome.time_seconds) / total_uses
            )

        # Save to Python genealogy store
        save_result = store.save_genealogy(gen)
        if save_result.is_err:
            return save_result

        # --- Sovereign Inversion: Forward to Rust Genealogy ---
        # Note: PromptForge forwarding is now handled via the Genealogy update in Rust
        bridge = _get_genealogy_bridge(str(store.store_path))
        if bridge is not None:
            try:
                import json as _json
                outcome_json = _json.dumps({
                    "morphism_id": problem_id,
                    "problem_id": problem_id,
                    "sbe_score": quality_score,
                    "verdict": {"Crystal": {
                        "confidence": "High" if quality_score >= 0.8 else "Medium",
                        "justification": outcome.notes,
                    }} if quality_score >= 0.5 else {"Terminate": {
                        "reason": "Below quality threshold",
                    }},
                    "alerts": [],
                    "rounds_used": 1,
                    "human_validated": False,
                    "timestamp": outcome.timestamp,
                })
                bridge.record_outcome(problem_id, outcome_json)

                # Also ensure PromptForge knows (if Rust Forge is active)
                # This might be redundant if Genealogy updates Forge, but for now we keep it explicit
                forge = _get_forge()
                if forge is not None:
                     forge.observe_outcome(problem_id, outcome_json)

            except Exception as bridge_err:
                 logger.debug("genealogy_outcome_forwarding_failed", error=str(bridge_err))

        return Ok(gen)

    except Exception:
        logger.exception(f"Failed to record LLM outcome for {problem_id}")

        return Ok(gen)

    except Exception as e:
        logger.exception(f"Failed to record LLM outcome for {problem_id}")
        return Err(str(e))



if __name__ == "__main__":
    # Quick self-test
    import tempfile

    with tempfile.TemporaryDirectory() as tmpdir:
        print("=" * 60)
        print("Test 1: Problem-Level Genealogy Store")
        print("=" * 60)

        store = PromptGenealogiesStore(
            Path(tmpdir) / "genealogy.json"
        )

        # Create sample geometry
        geometry = OmegaGeometry(
            morphism_type="compute",
            prompt_class="assertion",
            entropy=0.70,
            coherence=0.90,
            decidability=0.90,
            cost=1.0,
            novelty=0.50,
            intent_clarity=0.99,
            hostility=0.0,
        )

        # Create sample signature
        from .categorical_router import CategoricalDomain
        sig = CategoricalSignature(
            required_ops=[CategoricalOp.SHEAF, CategoricalOp.KAN_EXTENSION],
            domains=[CategoricalDomain.LOGIC_CATEGORICAL],
            keywords=["sheaf", "kan", "extension"],
            confidence=0.95,
        )

        # Record prompt generation
        result = record_prompt_generation(
            store,
            problem_id="000000001",
            title="Causal Set Theory as Sheaf Extension",
            omega_geometry=geometry,
            categorical_signature=sig,
            tier=0,
            prompt_content="TIER 0: Read Lambda-052 sheaf.py and Lambda-051 kan.py",
            strategy="kernel-anchored",
        )

        if result.is_ok:
            print("OK Recorded prompt generation")
        else:
            print(f"FAIL: {result.unwrap_err()}")

        # Record outcome
        outcome = LLMOutcome(
            solution_quality="high",
            time_seconds=327.0,
            tokens_used=4200,
            primitives_used=["Lambda-052", "Lambda-051", "catkit/adjunction"],
            confidence=0.95,
        )

        result = record_llm_outcome(store, "000000001", outcome)
        if result.is_ok:
            print("OK Recorded LLM outcome")
            gen = result.unwrap()
            if 0 in gen.effectiveness_by_tier:
                eff = gen.effectiveness_by_tier[0]
                print(f"   Tier 0 effectiveness: {eff.success_rate():.0%}")
        else:
            print(f"FAIL: {result.unwrap_err()}")

        print()
        print("=" * 60)
        print("Test 2: Morphism-Level DAG (Genealogy DAG)")
        print("=" * 60)

        dag = MorphismGenealogy(Path(tmpdir) / "morphism_dag.jsonl")

        # Register seed morphism
        seed = dag.register_seed("morph-001", content_hash="abc123")
        print(f"OK Registered seed: {seed.morphism_id} (gen: {seed.generation})")

        # Register children
        child1_result = dag.register_child("morph-002", "morph-001", "def456")
        if child1_result.is_ok:
            child1 = child1_result.unwrap()
            print(f"OK Registered child: {child1.morphism_id} (gen: {child1.generation})")
        else:
            print(f"FAIL: {child1_result.unwrap_err()}")

        child2_result = dag.register_child("morph-003", "morph-001", "ghi789")
        if child2_result.is_ok:
            child2 = child2_result.unwrap()
            print(f"OK Registered child: {child2.morphism_id} (gen: {child2.generation})")

        # Register grandchild
        grandchild_result = dag.register_child("morph-004", "morph-002", "jkl012")
        if grandchild_result.is_ok:
            grandchild = grandchild_result.unwrap()
            print(f"OK Registered grandchild: {grandchild.morphism_id} (gen: {grandchild.generation})")

        # Test ancestor_of
        print()
        ancestors = dag.ancestor_of("morph-004")
        print(f"Ancestors of morph-004: {ancestors}")
        assert ancestors == ["morph-002", "morph-001"], f"Expected ['morph-002', 'morph-001'], got {ancestors}"
        print("OK ancestor_of() works correctly")

        # Test descendants_of
        descendants = dag.descendants_of("morph-001")
        print(f"Descendants of morph-001: {descendants}")
        assert set(descendants) == {"morph-002", "morph-003", "morph-004"}, f"Wrong descendants: {descendants}"
        print("OK descendants_of() works correctly")

        # Test lineage_to_root
        lineage = dag.lineage_to_root("morph-004")
        lineage_ids = [n.morphism_id for n in lineage]
        print(f"Lineage to root from morph-004: {lineage_ids}")
        assert lineage_ids == ["morph-004", "morph-002", "morph-001"], f"Wrong lineage: {lineage_ids}"
        print("OK lineage_to_root() works correctly")

        # Test generation_depth
        depth = dag.generation_depth("morph-004")
        print(f"Generation depth of morph-004: {depth}")
        assert depth == 2, f"Expected 2, got {depth}"
        print("OK generation_depth() works correctly")

        # Test stats
        stats = dag.stats()
        print(f"DAG stats: {stats}")
        assert stats["total_morphisms"] == 4
        assert stats["seeds"] == 1
        assert stats["max_generation"] == 2
        print("OK stats() works correctly")

        print()
        print("=" * 60)
        print("All tests passed!")
        print("=" * 60)
