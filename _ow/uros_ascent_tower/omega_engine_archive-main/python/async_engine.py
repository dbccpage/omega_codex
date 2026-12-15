import asyncio
import numpy as np
from typing import Dict, List, Any

from omega_engines.anomalon_engine import run_anomalon_review
from omega_solvers.phi_l1_lp import solve_phi
from omega_operator_algebra.operator_algebra import (
    OperatorRegistry,
    CompositionTable,
    ClassificationInput,
    classify,
    DeclaredAction,
    TieRCertificate,
    lexicographic_tie_break,
)


class AsyncHomologicalEngine:
    """Asynchronous engine loop for concurrent homological prompt audits.

    Offloads CPU-bound SciPy LP solvers to thread pools to maintain async loop
    responsiveness, registers operators, and applies normal-form compression.
    """

    def __init__(self, num_workers: int = 4, max_operators: int = 64):
        self.num_workers = num_workers
        self.max_operators = max_operators
        self.queue: asyncio.Queue = asyncio.Queue()
        self.workers: List[asyncio.Task] = []
        self.results: Dict[str, Any] = {}

    async def start(self):
        """Start the async worker pool."""
        self.workers = [
            asyncio.create_task(self._worker_loop(i)) for i in range(self.num_workers)
        ]

    async def stop(self):
        """Stop all workers and wait for them to finish."""
        for _ in range(self.num_workers):
            await self.queue.put(None)
        await asyncio.gather(*self.workers, return_exceptions=True)

    async def submit(
        self, query_id: str, prompt: str, topology_type: str = "cycle"
    ) -> asyncio.Event:
        """Submit a query to the engine. Returns an event triggered when done."""
        done_event = asyncio.Event()
        await self.queue.put((query_id, prompt, topology_type, done_event))
        return done_event

    async def _worker_loop(self, worker_id: int):
        while True:
            item = await self.queue.get()
            if item is None:
                self.queue.task_done()
                break

            query_id, prompt, topology_type, done_event = item
            try:
                res = await self._process_query(prompt, topology_type)
                self.results[query_id] = res
            except Exception as e:
                self.results[query_id] = {
                    "engine": "AsyncHomologicalEngine",
                    "phase": "solver_dispatch",
                    "error_class": type(e).__name__,
                    "error_message": str(e),
                    "refusal_route": "ASYNC_ENGINE_RUNTIME_FAILURE",
                    "authority_effect": "None",
                }

            finally:
                self.queue.task_done()
                done_event.set()

    async def _process_query(self, prompt: str, topology_type: str) -> Dict[str, Any]:
        # 1. Run text metrics (fast CPU/Regex, run inline)
        review = run_anomalon_review("prompt", prompt)
        severities = [
            float(o.get("severity", 0.0))
            for o in review.get("obstruction", {}).get("obstructions", [])
        ]
        if not severities:
            severities = [0.1, 0.1, 0.1]

        n = len(severities)

        # 2. Build the selected graph topology
        if topology_type == "tree":
            # Linear tree: V = n + 1, E = n
            # Row e: -v_e + v_{e+1}
            d0 = np.zeros((n, n + 1))
            for i in range(n):
                d0[i, i] = -1.0
                d0[i, i + 1] = 1.0
        else:
            # Default to cycle graph: V = n, E = n
            d0 = np.zeros((n, n))
            for i in range(n):
                d0[i, i] = -1.0
                d0[i, (i + 1) % n] = 1.0

        omega = np.array(severities, dtype=float)
        phi1_before = float(np.sum(np.abs(omega)))

        # 3. Offload CPU-bound SciPy LP solver to thread pool to preserve async responsiveness
        # loop.run_in_executor / asyncio.to_thread runs it in a worker thread.
        f_star, h1, cert = await asyncio.to_thread(solve_phi, d0, omega)
        phi1_after = float(cert.phi1)

        # 4. Register operators
        registry = OperatorRegistry(max_operators=self.max_operators)
        seq = 0

        # C: Context embedding
        seq += 1
        registry.register(
            DeclaredAction(
                classify(ClassificationInput(has_context_declaration=True)),
                operator_label=f"context::async#{seq}",
                sequence=seq,
            )
        )

        # E: Exact repair (if reduction is significant)
        if phi1_before - phi1_after > 1e-9:
            seq += 1
            registry.register(
                DeclaredAction(
                    classify(ClassificationInput(has_exact_repair_witness=True)),
                    operator_label=f"exact_repair::async#{seq}",
                    sequence=seq,
                )
            )

        # R: Residual projection
        from fractions import Fraction

        residual_rep = tuple(Fraction(float(v)).limit_denominator(10**9) for v in h1)
        tier = lexicographic_tie_break([residual_rep])
        tie_ok = isinstance(tier, TieRCertificate)
        seq += 1
        registry.register(
            DeclaredAction(
                classify(
                    ClassificationInput(
                        has_residual_certificate=True,
                        attempts_residual_projection=True,
                        tie_policy_present=tie_ok,
                    )
                ),
                operator_label=f"residual_proj::async#{seq}",
                sequence=seq,
            )
        )

        # 5. Composition & normal-form compression
        actions = registry.all_actions()
        composable, canonical_form = registry.compose_all()
        compressed = CompositionTable.semantic_compress(actions) if composable else []

        return {
            "phi1_before": phi1_before,
            "phi1_after": phi1_after,
            "reduction": phi1_before - phi1_after,
            "composable": composable,
            "canonical_form": [c.name for c in canonical_form],
            "compressed_form": [c.name for c in compressed],
            "num_operators": len(actions),
        }
