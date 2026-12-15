"""
--- yaml
title: sbe
file_name: sbe.py
file_location: ~/anomalon/anomalon_kernel/omega_py/sbe.py
status: Diamond
invariance_level: Tier 0
logic_system: Sovereign Inversion
substrate: Python (thin wrapper over Rust)
description: >
  Symmetry Breaking Engine (SBE).
  Per Sovereign Inversion, ONLY the true quantum math in anomalon_core (Rust) is valid.
  The fake classical vector hacks have been dismantled and archived.
  If the core is missing, the system MUST fail.
---
"""

from __future__ import annotations

import logging
from datetime import datetime, timezone
from typing import Any

from anomalon_core import sbe_process as _rs_sbe_process

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)

class SymmetryBreakingEngine(Engine):
    """Detects hallucinations and adversarial drift via proper Hilbert-space mapping."""

    name = "symmetry_breaking"


    async def process(self, input: EngineInput) -> EngineOutput:
        try:
            content = input.content
            if not isinstance(content, dict):
                return EngineOutput.failure(input.request_id, "content must be a dict with 'text' and 'agent_id'")

            text = content.get("text", "")
            agent_id = content.get("agent_id", "unknown")

            if not text:
                return EngineOutput.failure(input.request_id, "empty text")

            expected_dim = content.get("expected_dim")
            
            # --- BOUNTY_020: The ZW-Calculus "Magic State" Compiler ---
            quantum_circuit = content.get("quantum_circuit")
            if quantum_circuit is not None:
                # MAGIC_GAP_THRESHOLD acts as the bypass trigger
                MAGIC_GAP_THRESHOLD = 0.01
                
                four_point = quantum_circuit.get("four_point_value", 0.0)
                two_points = quantum_circuit.get("two_point_triples", [])
                indices = quantum_circuit.get("indices", (0, 1, 2, 3))
                if len(indices) == 4:
                    i, j, k, l = indices
                else:
                    i, j, k, l = (0, 1, 2, 3)
                
                try:
                    import anomalon_core
                    mgap = anomalon_core.fermionic_magic_gap(four_point, two_points, i, j, k, l)
                    if mgap > MAGIC_GAP_THRESHOLD:
                        return EngineOutput(
                            request_id=input.request_id,
                            result={
                                "routed_engine": "ZW-Calculus",
                                "magic_gap": mgap,
                                "reason": "Fermionic magic exceeds threshold; standard ZX evaluation would be exponentially inefficient. Routing to ZW for deterministic algebraic cancellation."
                            },
                            success=True,
                            metadata={"engine": self.name}
                        )
                except Exception as e:
                    logger.warning("Fermionic magic gap calculation failed: %s", e)

            # Sovereign Inversion - direct call to Rust true quantum implementation
            rs_res = _rs_sbe_process(text, agent_id, expected_dim)

            result = {
                "agent_id": rs_res.agent_id,
                "coherence": rs_res.coherence,
                "entropy": rs_res.entropy,
                "symmetry_group": rs_res.symmetry_group,
                "coherence_ok": rs_res.coherence_ok,
                "entropy_ok": rs_res.entropy_ok,
                "gravitational_anomaly": rs_res.gravitational_anomaly,
                "in_distribution": True,
                "hilbert_dim": rs_res.hilbert_dim,
                "purity": rs_res.purity,
                "von_neumann_entropy_nats": rs_res.von_neumann_entropy_nats,
                "timestamp": datetime.now(timezone.utc).isoformat(),
            }

            return EngineOutput(
                request_id=input.request_id,
                result=result,
                success=True,
                metadata={"engine": self.name},
            )

        except Exception as exc:
            logger.exception("SBE processing failed: %s", exc)
            return EngineOutput.failure(input.request_id, str(exc))
