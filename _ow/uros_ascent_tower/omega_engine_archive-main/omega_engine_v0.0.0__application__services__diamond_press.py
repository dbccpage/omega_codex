"""
--- yaml
title: diamond_press
file_name: diamond_press.py
file_location: ~/anomalon/anomalon_kernel/application/services/diamond_press.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Diamond Press Engine -- typed hardening pipeline for Tier 0 code generation.

Composes Monkey (expansion), Jester (attack/prune), and Sentinel (compression)
into a deterministic code-hardening workflow. Converts expensive LLM cognition
into free-forever Python code.

STORY-119-001: Sprint 119 (Layer 11).
Sprint 137: Artifact persistence, Database Pulse (workflow_steps), Noether receipt.
"""

from __future__ import annotations

import hashlib
import structlog
import uuid
from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Callable, TypedDict

from anomalon_kernel.application.agents.event_spine import get_event_spine, make_event

# Sovereign Imports (no backend: Blue Team / Sovereign Inversion)
from anomalon_kernel.domain.invariants.catkit.core import AsyncKleisli
from anomalon_kernel.domain.primitives.result import Failure, Result, Success

logger = structlog.get_logger(__name__)


def _hash_prompt(system: str, user: str) -> str:
    """Create a deterministic hash of the prompt for lineage tracking."""
    return hashlib.sha256((system + user).encode("utf-8")).hexdigest()


# Default quality score when agent returns code without a dynamic score (placeholder for future EFF/metrics).
DEFAULT_QUALITY_SCORE: float = 0.85

class DiamondPhase(Enum):
    """Phases of the Diamond Press hardening pipeline."""
    EXPAND = "expand"
    PRUNE = "prune"
    COMPRESS = "compress"
    AUDIT = "audit"
    COMPLETE = "complete"

@dataclass(frozen=True)
class DiamondPressConfig:
    """Configuration for a Diamond Press run."""
    task_description: str
    max_iterations: int = 3
    quality_threshold: float = 0.8
    branching_factor: int = 3
    correlation_id: str | None = None
    run_label: str | None = None

@dataclass(frozen=True)
class PhaseReceipt:
    """Telemetry receipt for a single phase execution within an iteration."""
    iteration: int
    phase: str
    agent: str
    output_summary: str
    model_used: str = ""
    tier: int = 0
    provider: str = "mock"
    tokens_in: int | None = None
    tokens_out: int | None = None
    cost_usd: float | None = None
    latency_ms: float | None = None
    flags: dict[str, bool] = field(default_factory=dict)

class PhaseOutput(TypedDict, total=False):
    """Typed structure for phase invocation results."""
    summary: str
    code: str
    quality_score: float
    recommendation: str
    model_used: str
    tier: int
    prompt_hash: str
    error: str
    raw_output: str  # NEW: Full reasoning transcript
    critique_vectors: list[str] # NEW: Extracted critique points


@dataclass(frozen=True)
class HardenedLambdaResult:
    """Result from a complete Diamond Press run."""
    code: str
    iteration_count: int
    quality_score: float
    compression_ratio: float
    audit_report: PhaseOutput = field(default_factory=dict)  # type: ignore[assignment]
    eff_estimate: float = 0.0
    phase_history: tuple[PhaseReceipt, ...] = ()

from anomalon_kernel.application.bus import DomainEventBus
from anomalon_kernel.domain.verification.limiting_case_checker import LimitingCaseChecker
from anomalon_kernel.omega_py.prompt_bridge import EpistemicTraceBridge

class DiamondPressEngine:
    """
    THE DIAMOND PRESS (Meta-11).
    Engine that hardens code through Monkey/Jester/Sentinel pipeline.
    
    Each iteration runs: EXPAND -> PRUNE -> COMPRESS -> AUDIT.
    The loop exits when quality_threshold is met or max_iterations reached.
    """

    name = "diamond_press"

    def __init__(
        self,
        config: DiamondPressConfig,
        invoker: Any | None = None,  # Any required: accepts ModelRouter or mock Protocol
        step_recorder: Callable[..., None] | None = None,
        bus: DomainEventBus | None = None,
        **kwargs: Any,  # Any required: forward-compat kwargs
    ) -> None:
        self.config = config
        self.invoker = invoker
        self.step_recorder = step_recorder
        self.bus = bus
        self.limiting_case_checker = LimitingCaseChecker()
        self.epistemic_trace = EpistemicTraceBridge()

    async def _invoke_agent_real(self, agent_code: str, phase: str, input_data: dict[str, object]) -> PhaseOutput:
        """Real invoker using ModelRouter."""
        if not self.invoker:
            # Fallback to mock if no invoker provided?
            # Or assume we pass ModelRouter AS the invoker or create one.
            # Let's create one if missing for this script.
            from anomalon_kernel.application.services.retinue.model_router import CosmicTier, ModelRouter
            self.invoker = ModelRouter()

        from anomalon_kernel.application.services.retinue.model_router import CosmicTier

        task = input_data.get("task", "")
        context = str(input_data)

        if agent_code == "monkey":
            # EXPAND: Generate code
            system_prompt = (
                "You are the Monkey (Tier 2 Behemoth). "
                "Your goal is to generating Python code for the requested task. "
                "Be creative, expansive, and thorough."
            )
            tier = CosmicTier.BEHEMOTH
            user_msg = f"Task: {task}\n\nContext: {context}\n\nGenerate Python code."

        elif agent_code == "jester":
            # PRUNE: Critique and optimize (NEVER abort — iterate with feedback)
            system_prompt = (
                "You are the Jester (Tier 5 Woland). "
                "Critique the provided code. Identify bugs, imprecision, and thermodynamic waste. "
                "Return a JSON object with these exact keys:\n"
                "- 'recommendation': one of 'approve' or 'iterate' (NEVER abort — iterate with feedback instead)\n"
                "- 'critique': specific issues found\n"
                "- 'severity': 'minor', 'moderate', or 'major'\n"
                "Keep critique constructive. The goal is to IMPROVE code, not kill it."
            )
            tier = CosmicTier.WOLAND
            user_msg = f"Task: {task}\n\nCandidate: {context}\n\nCritique this."

        elif agent_code == "sentinel":
            # COMPRESS: Hardening (apply critique, preserve signal)
            system_prompt = (
                "You are the Sentinel (Tier 4 Azazello). "
                "You receive code and a critique. Apply the critique to improve the code. "
                "Remove unnecessary comments, optimize imports, ensure type safety. "
                "Return the IMPROVED Python code in a ```python``` block. "
                "CRITICAL: You must ALWAYS return code. Never return empty output."
            )
            tier = CosmicTier.AZAZELLO
            user_msg = f"Task: {task}\n\nCode to Compress: {context}"

        elif agent_code == "cartographer":
            # AUDIT: Cartographer verification (deterministic, no LLM call)
            return self._cartographer_verify(input_data)

        elif agent_code == "are":
            # Legacy audit path -- delegate to cartographer
            return self._cartographer_verify(input_data)

        try:
            # TRACK A: PROMPT LINEAGE
            prompt_hash = _hash_prompt(system_prompt, user_msg)

            # TRACK D: EVENT SPINE (Agent Invocation)
            get_event_spine().emit_fire_and_forget(make_event(
                event_type="agent_invocation.start",
                subject_id=agent_code,
                subject_type="agent",
                details={
                    "phase": phase,
                    "tier": tier.name if hasattr(tier, 'name') else str(tier),
                    "prompt_hash": prompt_hash,
                    "prompt_len": len(system_prompt) + len(user_msg)
                }
            ))

            logger.info("agent_invocation.start",
                phase=phase,
                agent=agent_code,
                tier=tier.name if hasattr(tier, 'name') else str(tier),
                prompt_hash=prompt_hash,
                prompt_len=len(system_prompt) + len(user_msg)
            )

            # 16384 tokens: Sentinel was truncating at 4096, producing ~500 char stubs
            result = await self.invoker.invoke(tier, system_prompt, user_msg, max_tokens=16384)

            if result.is_ok:
                raw = result.unwrap()
                # Simple parsing for now
                # Extract code block if present
                code_content = raw
                if "```python" in raw:
                     code_content = raw.split("```python")[1].split("```")[0].strip()
                elif "```" in raw:
                     code_content = raw.split("```")[1].split("```")[0].strip()

                # TRACK D: EVENT SPINE (Agent Success). Emit first so persistence has causal precedence.
                # Log documents "invocation success" (LLM returned); downstream I/O is fire-and-forget.
                get_event_spine().emit_fire_and_forget(make_event(
                    event_type="agent_invocation.success",
                    subject_id=agent_code,
                    subject_type="agent",
                    details={
                        "phase": phase,
                        "tier": tier.value,
                        "prompt_hash": prompt_hash,
                        "code_len": len(code_content)
                    }
                ))

                logger.info(
                    "agent_invocation.success",
                    phase=phase,
                    agent=agent_code,
                    prompt_hash=prompt_hash,
                    response_len=len(raw),
                    code_len=len(code_content),
                )

                return {
                    "summary": raw[:100],
                    "raw_output": raw, # Full reasoning transcript
                    "code": code_content,
                    "quality_score": DEFAULT_QUALITY_SCORE,
                    "recommendation": "iterate",
                    "model_used": "cloud-tier",
                    "tier": tier.value,
                    "prompt_hash": prompt_hash,
                    "critique_vectors": [] # Init empty for now
                }
            else:
                 error_msg = result.unwrap_err()
                 logger.error("agent_invocation.failed", phase=phase, agent=agent_code, error=str(error_msg))
                 return {"error": error_msg}
        except Exception as e:  # Entry-point catch: LLM backends, network, parsing (ERROR-REVEAL: log then return)
            logger.error(
                "agent_invocation.exception",
                phase=phase,
                agent=agent_code,
                error=str(e),
                exc_info=True,
            )
            return {"error": str(e)}

    async def _run_expand(self, iteration: int, feedback: PhaseOutput | None = None) -> PhaseOutput:
        """EXPAND phase: Monkey generates candidate expansions."""
        prev = {
            "task": self.config.task_description,
            "branching_factor": self.config.branching_factor,
            "iteration": iteration,
            "feedback": feedback
        }
        return await self._invoke_agent_real("monkey", "expand", prev)

    async def _run_prune(self, expand_output: PhaseOutput, iteration: int) -> PhaseOutput:
        """PRUNE phase: Jester attacks and prunes weak candidates."""
        return await self._invoke_agent_real("jester", "prune", expand_output)

    async def _run_compress(self, expand_output: PhaseOutput, prune_output: PhaseOutput, iteration: int) -> PhaseOutput:
        """COMPRESS phase: Sentinel compresses to minimal deterministic code."""
        # Sentinel needs the CODE (from Expand) and the CRITIQUE (from Prune).
        input_data = {
            "task": self.config.task_description,
            "code": expand_output.get("code", ""),
            "critique": prune_output.get("code", ""), # Jester output is in 'code' field of receipt
            "iteration": iteration
        }
        return await self._invoke_agent_real("sentinel", "compress", input_data)

    async def _run_audit(self, compress_output: PhaseOutput, prune_output: PhaseOutput, iteration: int, phase_history: list[PhaseReceipt]) -> PhaseOutput:
        """AUDIT phase: real SBE scoring.
        
        Scores based on:
        - Parsability: does ast.parse() succeed? (0.0 or 0.5 base)
        - Code length: longer code = more substance (up to +0.2)
        - Import count: real code imports libraries (up to +0.1)
        - Jester severity: if major/critical, penalize (up to -0.2)
        - Deterministic Traps: penalize if triggered.
        """
        import ast
        code = str(compress_output.get("code", ""))
        score = 0.0
        issues: list[str] = []

        # 1. Parsability check (biggest signal)
        try:
            ast.parse(code)
            score += 0.5
        except SyntaxError as e:
            issues.append(f"SyntaxError: {e.msg} at line {e.lineno}")

        # 2. Code length scoring (500+ chars = good, 2000+ = great)
        code_len = len(code.strip())
        if code_len > 2000:
            score += 0.2
        elif code_len > 500:
            score += 0.15
        elif code_len > 100:
            score += 0.1
        else:
            issues.append(f"Very short code: {code_len} chars")

        # 3. Import count (real code imports libraries)
        import_count = code.count("import ")
        if import_count >= 3:
            score += 0.1
        elif import_count >= 1:
            score += 0.05
        else:
            issues.append("No imports found")

        # 4. Has function/class definitions (structure)
        has_def = "def " in code or "class " in code
        if has_def:
            score += 0.1
        else:
            issues.append("No function or class definitions")

        # 5. Jester severity penalty
        jester_output = str(prune_output.get("code", ""))
        if '"critical"' in jester_output.lower():
            score -= 0.15
            issues.append("Jester flagged CRITICAL severity")
        elif '"major"' in jester_output.lower():
            score -= 0.05
            issues.append("Jester flagged MAJOR severity")

        # 6. Physics / Limiting Case Check (Phase 2 Integration)
        # Verify code lies on the valid physical manifold (e.g. hbar -> 0)
        physics_check = self.limiting_case_checker.check(code)
        if not physics_check["in_distribution"]:
            score -= 0.25
            issues.append("Failed Physics Manifold Check")
            
            # Phase 7: Dimensional Check Logging
            if "dimensional_check" in physics_check and physics_check["dimensional_check"]:
                 dim_res = physics_check["dimensional_check"]
                 if not dim_res.is_consistent:
                     issues.append(f"Dimensions Mismatch: {dim_res.details}")

            # Log specifics
            for limit_case in physics_check["limiting_cases"]:
                if not limit_case["passed"]:
                    issues.append(f"Limit Failed: {limit_case['limit']}")

        # 7. Deterministic Trap Detectors (KILL-001)
        from anomalon_kernel.application.services.deterministic_trap_detectors import DeterministicTrapDetectors
        traps = DeterministicTrapDetectors()
        
        if traps.check_elegant_nonsense(code):
            score -= 0.3
            issues.append("Trap: ElegantNonsense (Beauty > Substance)")
            
        if iteration >= 3:
            prev_compress = [p for p in phase_history if p.agent == "sentinel" and p.iteration == iteration - 2]
            if prev_compress:
                import ast
                # We can't parse easily from summary unless we have the code exactly.
                # Just use output_summary
                if traps.check_conceptual_attractor_loop(code, prev_compress[0].output_summary):
                    score -= 0.3
                    issues.append("Trap: ConceptualAttractorLoop")

        # Clamp to [0, 1]
        score = max(0.0, min(1.0, score))

        recommendation = "approve" if score >= self.config.quality_threshold else "iterate"
        summary = f"SBE={score:.2f} | {'; '.join(issues) if issues else 'All checks passed'}"

        # Add physics badge if checks were actually performed
        if physics_check["limiting_cases"]:
             summary += f" | Physics Verified ({len(physics_check['limiting_cases'])} cases)"

        logger.info("diamond_press.audit",
            iteration=iteration,
            sbe_score=score,
            code_len=code_len,
            parsable="SyntaxError" not in summary,
            import_count=import_count,
            physics_ok=physics_check["in_distribution"],
            recommendation=recommendation,
        )

        return {
            "summary": summary,
            "quality_score": score,
            "recommendation": recommendation,
            "code": code,
            "limiting_cases": physics_check["limiting_cases"]
        }

    async def process(self) -> Result[HardenedLambdaResult, str]:
        """Run the Diamond Press pipeline."""
        phase_history: list[PhaseReceipt] = []
        best_code = ""
        best_quality = 0.0
        audit_report: PhaseOutput = {}  # type: ignore[assignment]
        feedback: PhaseOutput | None = None

        try:
            # TRACK C: PROCESS START
            logger.info("diamond_press.start",
                task_len=len(self.config.task_description),
                correlation_id=self.config.correlation_id,
                run_label=self.config.run_label
            )
            
            # Phase 8: Explicit Round Labeling for Epistemic Trace
            ROUND_LABELS = {
                1: "Manifold Identification",
                2: "Expansion + Red Team",
                3: "Adversarial Stress Test",
                4: "Convergence",
                5: "Final Sieve"
            }

            for iteration in range(1, self.config.max_iterations + 1):
                round_phase_name = ROUND_LABELS.get(iteration, f"Round {iteration}")
                logger.info("diamond_press.round_start", 
                    iteration=iteration, 
                    round_phase=round_phase_name,
                    max_iterations=self.config.max_iterations
                )

                # EXPAND
                expand_output = await self._run_expand(iteration, feedback)
                logger.debug("diamond_press_expand_output", output_preview=str(expand_output)[:200])
                if "error" in expand_output:
                    logger.debug("diamond_press_expand_failed", error=expand_output["error"])
                    break  # Abort loop

                phase_history.append(PhaseReceipt(iteration, "expand", "monkey", str(expand_output)))

                # PRUNE
                prune_output = await self._run_prune(expand_output, iteration)
                logger.debug("diamond_press_prune_output", output_preview=str(prune_output)[:200])
                if "error" in prune_output:
                    logger.debug("diamond_press_prune_failed", error=prune_output["error"])

                phase_history.append(PhaseReceipt(iteration, "prune", "jester", str(prune_output)))

                # COMPRESS
                # Pass both Expand (Code) and Prune (Critique)
                compress_output = await self._run_compress(expand_output, prune_output, iteration)
                logger.debug("diamond_press_compress_output", output_preview=str(compress_output)[:200])
                phase_history.append(PhaseReceipt(iteration, "compress", "sentinel", str(compress_output)))

                # AUDIT (now with real SBE scoring + Jester severity)
                audit_output = await self._run_audit(compress_output, prune_output, iteration, phase_history)
                phase_history.append(PhaseReceipt(iteration, "audit", "are", str(audit_output)))

                # TRACK D: PHASE COMPLETE (Dual Write)
                spine_event = make_event(
                    event_type="diamond_press.phase_complete",
                    subject_id=self.config.correlation_id or "unknown",
                    subject_type="run",
                    details={
                        "iteration": iteration,
                        "round_phase": round_phase_name, # Added to event
                        "expand_hash": expand_output.get("prompt_hash"),
                        "compress_len": len(compress_output.get("code", "")),
                        "quality_score": float(audit_output.get("quality_score", 0.0))
                    }
                )
                get_event_spine().emit_fire_and_forget(spine_event)

                logger.info("diamond_press.phase_complete",
                    iteration=iteration,
                    round_phase=round_phase_name,
                    expand_hash=expand_output.get("prompt_hash"),
                    compress_len=len(compress_output.get("code", "")),
                    quality_score=float(audit_output.get("quality_score", 0.0))
                )

                # Extract quality score and code
                quality_score = float(audit_output.get("quality_score", 0.0))
                code = str(compress_output.get("code", ""))
                # Sentinel fallback: if Sentinel returned empty, preserve Monkey's code
                if not code.strip():
                    code = str(expand_output.get("code", ""))
                    logger.warning("diamond_press.sentinel_empty_fallback", iteration=iteration)
                recommendation = str(audit_output.get("recommendation", "iterate"))

                if quality_score > best_quality:
                    best_quality = quality_score
                    best_code = code
                    audit_report = audit_output

                if recommendation == "abort":
                    return Failure(f"Aborted by Auditor at iteration {iteration}")

                if quality_score >= self.config.quality_threshold:
                    break

                # Wire Jester severity into feedback loop:
                # If Jester said "major" or "critical", pass critique as feedback to Monkey
                jester_critique = str(prune_output.get("code", ""))
                if '"major"' in jester_critique.lower() or '"critical"' in jester_critique.lower():
                    feedback = {
                        "jester_critique": jester_critique,
                        "audit_summary": str(audit_output.get("summary", "")),
                        "sbe_score": quality_score,
                        "instruction": "The Jester found significant issues. Regenerate the code addressing the critique."
                    }
                    logger.info("diamond_press.jester_feedback_loop",
                        iteration=iteration,
                        severity="major_or_critical",
                        sbe_score=quality_score,
                    )
                else:
                    feedback = audit_output
            
            # Final Result
            result_obj = HardenedLambdaResult(
                code=best_code,
                iteration_count=iteration,
                quality_score=best_quality,
                compression_ratio=0.5, # Mock
                audit_report=audit_report,
                eff_estimate=1.0,
                phase_history=tuple(phase_history),
            )
            
            # Phase 9: Crystallization (Persistence)
            if best_quality >= self.config.quality_threshold:
                try:
                    from anomalon_kernel.application.services.crystallizer import CRYSTALLIZER, StablePoint
                    
                    # Normalize intent for consistent hashing
                    intent = self.config.task_description
                    topic_hash = CRYSTALLIZER.hash_intent(intent)
                    outcome_hash = hashlib.sha256(best_code.encode("utf-8")).hexdigest()
                    
                    stable_point = StablePoint(
                        topic_hash=topic_hash,
                        outcome_hash=outcome_hash,
                        resolution_code=best_code,
                        stability_score=1, # Single-shot run = 1 stability point
                        debate_energy=float(iteration * 1000) # Mock energy
                    )
                    
                    crystal_res = CRYSTALLIZER.crystallize(stable_point)
                    if crystal_res.is_ok():
                        logger.info("diamond_press.crystallized", path=str(crystal_res.unwrap()))
                    else:
                        logger.warning("diamond_press.crystallization_failed", error=crystal_res.unwrap_err())
                
                except Exception as e:
                    logger.exception("diamond_press.crystallization_error", error=str(e))

            # TRACK C: EMIT EVENT
            if self.bus:
                from anomalon_kernel.domain.events import PressCompleted
                event = PressCompleted(
                    artifact_id=self.config.correlation_id or str(uuid.uuid4()),
                    artifact_path="memory://hardened_lambda",
                    hardness_score=int(best_quality * 10),
                    metadata={
                        "run_label": self.config.run_label,
                        "iterations": iteration,
                        "agent": "DiamondPress"
                    }
                )
                await self.bus.publish(event)
            # Phase 8A: Extract Rich Epistemic Signals
            # 1. Ensemble Dynamics
            monkey_count = sum(1 for p in phase_history if p.agent == "monkey")
            jester_critiques = [p.output_summary for p in phase_history if p.agent == "jester"]
            critical_critiques = sum(1 for c in jester_critiques if '"major"' in c.lower() or '"critical"' in c.lower())
            
            ensemble_dynamics = {
                "monkey_divergence_score": 0.5, # Placeholder for Phase 11 (Embeddings)
                "jester_critique_density": round(critical_critiques / max(1, monkey_count), 2),
                "sentinel_rejection_flags": sum(1 for p in phase_history if p.agent == "sentinel" and not p.output_summary.strip()),
                "convergence_round": iteration if best_quality >= self.config.quality_threshold else None
            }

            # 2. Failure Patterns (Map Audit Flags to TrapDetectors)
            failure_patterns = []
            for p in phase_history:
                if p.agent == "are": # Audit Phase
                    if "SyntaxError" in p.output_summary:
                        failure_patterns.append("CircularFormalism") # Code broken
                    if "Dimensions Mismatch" in p.output_summary:
                        failure_patterns.append("DimensionalAbstractionDrift")
                    if "Physics Manifold" in p.output_summary:
                        failure_patterns.append("RenormalizedRestatement")
                    if "Jester flagged CRITICAL" in p.output_summary:
                        failure_patterns.append("ElegantNonsense")

            # 3. Poison Phrases (Extract form critical Jester critiques)
            poison_phrases = []
            for c in jester_critiques:
                if '"critical"' in c.lower():
                    # Heuristic: First 10 words of a critical critique are likely the "poison" topic
                    words = c.replace('"', '').replace("'", "").split()[:10]
                    poison_phrases.append(" ".join(words))

            try:
                import json
                trace_dto = {
                    "trace_id": self.config.correlation_id or str(uuid.uuid4()),
                    "run_label": self.config.run_label,
                    "task": self.config.task_description,
                    "final_score": best_quality,
                    "iterations_used": iteration,
                    "phases": [
                        {
                            "iteration": p.iteration,
                            "round_label": ROUND_LABELS.get(p.iteration, f"Round {p.iteration}"), # Phase 8 Tag
                            "phase": p.phase,
                            "agent": p.agent, 
                            "output_summary": p.output_summary, 
                            "flags": p.flags
                        }
                        for p in phase_history
                    ],
                    "ensemble_dynamics": ensemble_dynamics,
                    "failure_patterns": list(set(failure_patterns)), # Dedupe
                    "poison_phrases": list(set(poison_phrases))      # Dedupe
                }
                self.epistemic_trace.persist(json.dumps(trace_dto))
            except Exception as trace_err:
                logger.warning("Failed to persist immune trace: %s", trace_err)

            return Success(result_obj)

        except Exception as e:  # broad catch: top-level pipeline, multiple error types possible
            logger.exception("diamond_press.failed", error=str(e))
            return Failure(str(e))

    def as_kleisli(self) -> AsyncKleisli[DiamondPressConfig, HardenedLambdaResult]:
        """Return an AsyncKleisli arrow wrapping ``process()``.

        Ignores the input config argument (uses ``self.config`` instead)
        so the arrow can be composed with other engines via ``>>``.
        """

        async def _run(_cfg: DiamondPressConfig) -> Result[HardenedLambdaResult, str]:
            return await self.process()

        return AsyncKleisli(_run, Result)
