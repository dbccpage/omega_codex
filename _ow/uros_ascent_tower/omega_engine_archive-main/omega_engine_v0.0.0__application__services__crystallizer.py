"""
--- yaml
title: crystallizer
file_name: crystallizer.py
file_location: ~/anomalon/anomalon_kernel/application/services/crystallizer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

"""
--- yaml
title: crystallizer
file_name: crystallizer.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Diamond
invariance_level: Tier 15 (Integration)
logic_system: Fixed Point Theory / Kleisli Category
substrate: Python
---
"""

"""
The Self-Correcting Crystallizer (Omega).

"I do not guess; I know. If I have solved this before, the answer is already
written. If I have not, I will solve it once, verify it against the laws of
physics, and carve it into the bedrock so that I never have to solve it again."

Phase 2: CrystallizerEngine
Phase 3: O(1) Interceptor (UMI)

Constraints:
- Truth is a Fixed Point: f(f(x)) = f(x).
- Noether's Audit: Compression must conserve invariants.
- Anti-Bullshit: Trust side-effects (disk, exit codes), not logs.
- Category Rigor: All morphisms in Kleisli(Result).
"""

import hashlib
import logging
import textwrap
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Universal Meta-Index (UMI)
# Maps intent vectors (hashes) to Hardened Lambda file paths.
# This is the O(1) lookup table.
# ---------------------------------------------------------------------------

@dataclass
class UMIEntry:
    """A single entry in the Universal Meta-Index."""
    intent_hash: str
    lambda_path: Path
    created_at: datetime
    touch_count: int = 0
    confidence: float = 1.0


class UniversalMetaIndex:
    """
    The O(1) Interceptor's Memory.

    Maps intent hashes to hardened lambda paths.
    Persisted as a JSON manifest alongside the lambdas.
    """

    def __init__(self, index_path: Path | None = None):
        if index_path is None:
            from anomalon_kernel.infrastructure.configuration.config import config
            index_path = config.paths.HARDENED_LAMBDAS_DIR / ".umi.json"
        self.index_path = index_path
        self._index: Dict[str, UMIEntry] = {}
        self._load()

    def _load(self):
        """Load index from disk (Anti-Bullshit: trust the file, not memory)."""
        import json
        if self.index_path.exists():
            try:
                with open(self.index_path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                for key, val in data.items():
                    self._index[key] = UMIEntry(
                        intent_hash=val["intent_hash"],
                        lambda_path=Path(val["lambda_path"]),
                        created_at=datetime.fromisoformat(val["created_at"]),
                        touch_count=val.get("touch_count", 0),
                        confidence=val.get("confidence", 1.0),
                    )
            except Exception as e:
                logger.warning(f"UMI load failed: {e}. Starting fresh.")

    def _persist(self):
        """Write index to disk (Side-Effect = Truth)."""
        import json
        self.index_path.parent.mkdir(parents=True, exist_ok=True)
        data = {}
        for key, entry in self._index.items():
            data[key] = {
                "intent_hash": entry.intent_hash,
                "lambda_path": str(entry.lambda_path),
                "created_at": entry.created_at.isoformat(),
                "touch_count": entry.touch_count,
                "confidence": entry.confidence,
            }
        with open(self.index_path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)

    def lookup(self, intent_hash: str) -> Optional[UMIEntry]:
        """O(1) lookup. Returns entry if exists, None otherwise."""
        entry = self._index.get(intent_hash)
        if entry:
            entry.touch_count += 1
            self._persist()
        return entry

    def register(self, intent_hash: str, lambda_path: Path,
                 confidence: float = 1.0) -> UMIEntry:
        """Register a new Hardened Lambda in the index."""
        entry = UMIEntry(
            intent_hash=intent_hash,
            lambda_path=lambda_path,
            created_at=datetime.now(),
            confidence=confidence,
        )
        self._index[intent_hash] = entry
        self._persist()
        logger.info(f"UMI: Registered {intent_hash[:12]}... -> {lambda_path}")
        return entry


# ---------------------------------------------------------------------------
# The Crystallizer Engine (Phase 2)
# ---------------------------------------------------------------------------

@dataclass
class StablePoint:
    """A convergent debate outcome ready for crystallization."""
    topic_hash: str
    outcome_hash: str
    resolution_code: str
    stability_score: int  # Number of times this outcome was reached
    debate_energy: float  # Total tokens spent on this debate


class CrystallizerEngine:
    """
    The Self-Correcting Crystallizer.

    Monitors: Event Spine for COUNCIL_DEBATE_CONVERGENCE.
    Transmutes: Agreed logic -> Kolmogorov-compressed pure function.
    Latches: Writes to .intelligence/.knowledge/.hardened_lambdas/.
    Indexes: Updates UMI for O(1) retrieval.
    """

    def __init__(
        self,
        output_dir: Path | None = None,
        umi: Optional[UniversalMetaIndex] = None,
    ):
        if output_dir is None:
            from anomalon_kernel.infrastructure.configuration.config import config
            output_dir = config.paths.HARDENED_LAMBDAS_DIR
        self.output_dir = output_dir
        self.umi = umi or UniversalMetaIndex()
        self.output_dir.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def hash_intent(intent: str) -> str:
        """Normalize and hash an intent string."""
        normalized = " ".join(intent.strip().lower().split())
        return hashlib.sha256(normalized.encode("utf-8")).hexdigest()

    # ------------------------------------------------------------------
    # Phase 2.1: Monitor (Detect Convergence)
    # ------------------------------------------------------------------

    def detect_convergence(
        self, debate_log: List[Dict[str, Any]]
    ) -> Result[List[StablePoint], str]:
        """
        Scan a debate log for convergence events.

        A convergence event occurs when agents reach the same conclusion
        (outcome_hash) >= 5 times for the same topic.

        Morphism: List[DebateEntry] -> Result[List[StablePoint], str]
        """
        stability_map: Dict[str, Dict[str, Any]] = {}

        for entry in debate_log:
            topic = entry.get("topic_hash", "")
            outcome = entry.get("outcome_hash", "")
            code = entry.get("resolution_code", "")
            energy = entry.get("token_cost", 0.0)

            if not topic or not outcome:
                continue

            key = f"{topic}:{outcome}"
            if key not in stability_map:
                stability_map[key] = {
                    "topic_hash": topic,
                    "outcome_hash": outcome,
                    "resolution_code": code,
                    "count": 0,
                    "energy": 0.0,
                }
            stability_map[key]["count"] += 1
            stability_map[key]["energy"] += energy
            # Keep the latest resolution code
            if code:
                stability_map[key]["resolution_code"] = code

        stable_points = [
            StablePoint(
                topic_hash=v["topic_hash"],
                outcome_hash=v["outcome_hash"],
                resolution_code=v["resolution_code"],
                stability_score=v["count"],
                debate_energy=v["energy"],
            )
            for v in stability_map.values()
            if v["count"] >= 5  # Rule of 5
        ]

        if not stable_points:
            return Err("No convergence detected (Rule of 5 not met).")

        return Ok(stable_points)

    # ------------------------------------------------------------------
    # Phase 2.2: Transmute (Compress to Kolmogorov Limit)
    # ------------------------------------------------------------------

    def compress_to_lambda(
        self, stable_point: StablePoint
    ) -> Result[str, str]:
        """
        The Sentinel's Squeeze.

        Takes resolution code and strips it to its minimal form:
        1. Remove comments.
        2. Remove type hints (they're in the docstring).
        3. Dedent.
        4. Validate it's syntactically valid Python.

        Morphism: StablePoint -> Result[str, str]
        """
        code = stable_point.resolution_code
        if not code or not code.strip():
            return Err("Empty resolution code. Cannot crystallize void.")

        # Strip comments (lines starting with #)
        lines = code.split("\n")
        stripped = [
            line for line in lines
            if not line.strip().startswith("#")
        ]
        compressed = "\n".join(stripped)
        compressed = textwrap.dedent(compressed).strip()

        # Anti-Bullshit: Validate syntax
        try:
            compile(compressed, "<crystallized>", "exec")
        except SyntaxError as e:
            return Err(f"Syntax error in crystallized code: {e}")

        return Ok(compressed)

    # ------------------------------------------------------------------
    # Phase 2.3: Noether Audit (Invariant Conservation)
    # ------------------------------------------------------------------

    def noether_audit(
        self, original: str, compressed: str
    ) -> Result[bool, str]:
        """
        Verify that compression conserved functional invariants.

        Magic Gap Detection:
        - If compressed code has fewer function definitions than original,
          that's a Magic Gap (Effect without Cause).
        - If compressed code introduces new imports, that's an Injection.

        Morphism: (Original, Compressed) -> Result[bool, str]
        """
        import ast

        try:
            orig_tree = ast.parse(original)
            comp_tree = ast.parse(compressed)
        except SyntaxError as e:
            return Err(f"AST parse failed: {e}")

        # Count function definitions
        orig_funcs = {
            node.name
            for node in ast.walk(orig_tree)
            if isinstance(node, ast.FunctionDef)
        }
        comp_funcs = {
            node.name
            for node in ast.walk(comp_tree)
            if isinstance(node, ast.FunctionDef)
        }

        lost_funcs = orig_funcs - comp_funcs
        if lost_funcs:
            return Err(
                f"Noether Violation: Functions lost in compression: {lost_funcs}. "
                f"Effect without Cause detected."
            )

        # Check for injected imports
        orig_imports = {
            node.names[0].name if isinstance(node, ast.Import) else node.module
            for node in ast.walk(orig_tree)
            if isinstance(node, (ast.Import, ast.ImportFrom))
        }
        comp_imports = {
            node.names[0].name if isinstance(node, ast.Import) else node.module
            for node in ast.walk(comp_tree)
            if isinstance(node, (ast.Import, ast.ImportFrom))
        }

        injected = comp_imports - orig_imports
        if injected:
            return Err(
                f"Noether Violation: New imports injected during compression: {injected}. "
                f"Map-Territory breach."
            )

        return Ok(True)

    # ------------------------------------------------------------------
    # Phase 2.4: Latch (Write to Disk)
    # ------------------------------------------------------------------

    def latch_to_disk(
        self, stable_point: StablePoint, compressed_code: str
    ) -> Result[Path, str]:
        """
        Write the Hardened Lambda to disk.

        Anti-Bullshit: The ONLY truth is the file on disk.
        If this function returns Ok(path), the file EXISTS.

        Morphism: (StablePoint, Code) -> Result[Path, str]
        """
        filename = f"crystal_{stable_point.outcome_hash[:12]}.py"
        target_path = self.output_dir / filename

        header = textwrap.dedent(f'''\
            """
            Hardened Lambda (Crystallized).
            Topic: {stable_point.topic_hash[:12]}
            Outcome: {stable_point.outcome_hash[:12]}
            Stability: {stable_point.stability_score} convergences
            Energy Saved: {stable_point.debate_energy:.0f} tokens/invocation
            Crystallized: {datetime.now().isoformat()}
            """
        ''')

        full_code = header + "\n" + compressed_code + "\n"

        try:
            target_path.write_text(full_code, encoding="utf-8")
        except Exception as e:
            return Err(f"Disk write failed: {e}")

        # Anti-Bullshit: Verify the file actually exists
        if not target_path.exists():
            return Err("Latch failed: File does not exist after write.")

        return Ok(target_path)

    # ------------------------------------------------------------------
    # Phase 2.5: Full Pipeline (Kleisli Composition)
    # ------------------------------------------------------------------

    def crystallize(
        self, stable_point: StablePoint
    ) -> Result[Path, str]:
        """
        The Full Diamond Press -> Crystal Pipeline.

        Kleisli composition:
        detect -> compress -> audit -> latch -> index

        Morphism: StablePoint -> Result[Path, str]
        """
        # Step 1: Compress
        compress_result = self.compress_to_lambda(stable_point)
        if compress_result.is_err:
            return compress_result

        compressed = compress_result.unwrap()

        # Step 2: Noether Audit
        audit_result = self.noether_audit(
            stable_point.resolution_code, compressed
        )
        if audit_result.is_err:
            return Err(f"Noether Audit Failed: {audit_result.unwrap_err()}")

        # Step 3: Latch to Disk
        latch_result = self.latch_to_disk(stable_point, compressed)
        if latch_result.is_err:
            return latch_result

        target_path = latch_result.unwrap()

        # Step 4: Index in UMI (Hash-based O(1) lookup)
        self.umi.register(
            intent_hash=stable_point.topic_hash,
            lambda_path=target_path,
            confidence=min(stable_point.stability_score / 10.0, 1.0),
        )

        # Step 5: Commit to Vector Memory (Semantic lookup)
        # This enables UROS R-Tier: semantic duplicates can be recognized
        # even when their exact hashes differ.
        try:
            from anomalon_kernel.application.services.memory_bridge import MEMORY_BRIDGE
            MEMORY_BRIDGE.commit_lambda(
                intent_text=stable_point.topic_hash,
                lambda_path=str(target_path),
                code=compressed,
            )
        except Exception as e:
            # Vectorization is best-effort. UMI is the primary index.
            logger.warning(f"Vector commit failed (non-fatal): {e}")

        logger.info(
            f"Crystallized: {stable_point.topic_hash[:12]} -> {target_path} "
            f"(saved {stable_point.debate_energy:.0f} tokens/future invocation)"
        )

        return Ok(target_path)


# ---------------------------------------------------------------------------
# Phase 3: The O(1) Interceptor (The Sovereign Guard)
# ---------------------------------------------------------------------------

class SovereignInterceptor:
    """
    The O(1) Guard.

    Before spawning any agent pipeline:
    1. Hash the user's intent.
    2. Query the UMI.
    3. IF match (confidence > 0.99): EXECUTE the Hardened Lambda. Cost: 0 tokens.
    4. ELSE: Spawn the Diamond Press.
    """

    def __init__(
        self,
        umi: Optional[UniversalMetaIndex] = None,
        crystallizer: Optional[CrystallizerEngine] = None,
    ):
        self.umi = umi or UniversalMetaIndex()
        self.crystallizer = crystallizer or CrystallizerEngine(umi=self.umi)

    def intercept(self, user_intent: str) -> Result[Any, str]:
        """
        The Sovereign Guard's Decision.

        Morphism: UserIntent -> Result[Response, str]
        """
        intent_hash = CrystallizerEngine.hash_intent(user_intent)

        # O(1) Lookup
        entry = self.umi.lookup(intent_hash)

        if entry and entry.confidence >= 0.99:
            # DIAMOND PATH: Execute Hardened Lambda
            return self._execute_hardened(entry)
        else:
            # GOO PATH: Spawn Diamond Press
            return Err(
                f"No crystal found for intent {intent_hash[:12]}. "
                f"Spawning Diamond Press (full cost)."
            )

    def _execute_hardened(self, entry: UMIEntry) -> Result[Any, str]:
        """
        Execute a Hardened Lambda from disk.

        Anti-Bullshit: Load and exec the file. Trust the exit code.
        """
        if not entry.lambda_path.exists():
            return Err(
                f"Crystal {entry.lambda_path} missing from disk. "
                f"UMI is stale. Purging entry."
            )

        # Security: Validate path is within allowed boundaries
        allowed_root = Path(__file__).resolve().parent.parent
        try:
            resolved_path = entry.lambda_path.resolve()
            if not resolved_path.is_relative_to(allowed_root):
                return Err(
                    f"Security: Lambda path {entry.lambda_path} outside allowed root {allowed_root}"
                )
            # Validate file extension
            if resolved_path.suffix != ".py":
                return Err(
                    f"Security: Lambda path {entry.lambda_path} must have .py extension"
                )
        except (ValueError, OSError) as e:
            return Err(f"Security: Path validation failed: {e}")

        try:
            # Load the module
            code = entry.lambda_path.read_text(encoding="utf-8")
            namespace: Dict[str, Any] = {}
            exec(compile(code, str(entry.lambda_path), "exec"), namespace)

            logger.info(
                f"O(1) HIT: Executed {entry.lambda_path} "
                f"(touch #{entry.touch_count}, 0 tokens spent)"
            )

            return Ok({
                "source": "hardened_lambda",
                "path": str(entry.lambda_path),
                "touch_count": entry.touch_count,
                "tokens_spent": 0,
            })

        except Exception as e:
            return Err(f"Hardened Lambda execution failed: {e}")


# ---------------------------------------------------------------------------
# Singleton Instances
# ---------------------------------------------------------------------------

UMI = UniversalMetaIndex()
CRYSTALLIZER = CrystallizerEngine(umi=UMI)
INTERCEPTOR = SovereignInterceptor(umi=UMI, crystallizer=CRYSTALLIZER)
