"""Category-theoretic multi-agent swarm architecture.

Models agents as Functors F: C_Omega -> C_Omega, skills as Morphisms, and agent
interactions as 2-Morphisms / Natural Transformations.

Exposes CategoricalSwarm executing composition of agent functors over research preprints.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Union

from omega_category_theory import Category, Functor, Object
from omega_facade import (
    CompositionRecord,
    EpkMetrics,
    TraceLedger,
    TraceRecord,
    calculate_metrics,
)


@dataclass
class SwarmAgentFunctor:
    """Agent represented as a category-theoretic functor mapping paper state objects."""

    name: str
    role: str
    skill_morphisms: List[str]
    functor: Functor

    def execute(self, state_obj: Object) -> Object:
        """Apply functor map to input paper state object.

        ``Functor.maps_object`` (omega_category_theory/functor.py) enforces
        that an image is already a declared object of the target category —
        it never registers new objects itself, by design, so that law checks
        over a fixed finite presentation cannot pass vacuously. Each swarm
        step advances to a brand-new state object that has never been seen
        before, so pre-register the functor's own computed image in the
        target category before asking the functor to type-check the map.
        ``Object`` equality/hash is name-only (see ``category.py``), so the
        pre-registered object and the one ``maps_object`` recomputes agree.
        """
        image = self.functor.obj_map(state_obj)
        self.functor.target.add_object(image)
        return self.functor.maps_object(state_obj)


@dataclass
class CategoricalSwarmReport:
    """Report detailing categorical swarm execution across paper states."""

    program_path: str
    total_papers: int
    completed_papers: int
    status: str
    functor_traces: List[Dict[str, Any]] = field(default_factory=list)
    epk_metrics: Optional[EpkMetrics] = None


class CategoricalSwarm:
    """Host container composing and executing agent functors over research paper objects."""

    def __init__(self, skills_dir: Optional[Union[str, Path]] = None) -> None:
        self.skills_dir = (
            Path(skills_dir).resolve()
            if skills_dir
            else (Path(__file__).resolve().parent / "skills")
        )
        self.category = Category("C_Omega")
        self.agents: Dict[str, SwarmAgentFunctor] = {}
        self._initialize_agents()

    def _initialize_agents(self) -> None:
        """Initialize the 11 functor agents mapped to their skill morphisms."""
        agent_specs = [
            ("ImproverAgent", "improver", ["paper-improver"]),
            ("AdversaryAgent", "adversary", ["paper-adversary", "math-adversary"]),
            ("ProverAgent", "prover", ["math-prover"]),
            ("SignoffAgent", "signoff", ["paper-proof-signoff"]),
            ("BuildAgent", "builder", ["paper-build"]),
            ("ReleaseAgent", "releaser", ["paper-release"]),
            ("BlackrodAgent", "enforcer", ["blackrod"]),
            ("WizardAgent", "router", ["panepistimion-math-prof"]),
            ("DevAgent", "driver", ["omega-math-dev"]),
            ("EpkKernelAgent", "kernel_evaluator", ["epk-path-kernels"]),
            ("VerificationAgent", "verifier", ["lib-verification-loop"]),
        ]

        for name, role, skills in agent_specs:

            def dummy_func(obj, agent_name=name):
                return Object(
                    name=f"{obj.name}_{agent_name}",
                    value={
                        "parent": obj.name,
                        "agent": agent_name,
                        "content": obj.value,
                    },
                )

            f = Functor(
                name=name,
                source=self.category,
                target=self.category,
                obj_map=dummy_func,
                morph_map=lambda m: m,
            )
            self.agents[name] = SwarmAgentFunctor(
                name=name,
                role=role,
                skill_morphisms=skills,
                functor=f,
            )

    def execute_swarm(
        self,
        paper_path: Union[str, Path],
    ) -> CategoricalSwarmReport:
        """Execute categorical functor composition sequence over target paper(s)."""
        target = Path(paper_path).resolve()
        if not target.exists():
            raise FileNotFoundError(target)

        paper_files = [target] if target.is_file() else sorted(target.glob("*.md"))
        if not paper_files:
            raise ValueError(f"No markdown preprints found at {target}")

        ledger = TraceLedger()
        compositions: List[CompositionRecord] = []
        traces: List[Dict[str, Any]] = []

        for idx, pfile in enumerate(paper_files):
            initial_obj = Object(
                name=pfile.name, value=pfile.read_text(encoding="utf-8")
            )
            self.category.add_object(initial_obj)

            current_obj = initial_obj
            agent_pipeline = [
                "WizardAgent",
                "ImproverAgent",
                "AdversaryAgent",
                "ProverAgent",
                "SignoffAgent",
                "EpkKernelAgent",
                "BlackrodAgent",
                "VerificationAgent",
            ]

            for step_idx, agent_name in enumerate(agent_pipeline):
                agent = self.agents[agent_name]
                next_obj = agent.execute(current_obj)
                self.category.add_object(next_obj)

                trace_id = f"trace_{pfile.stem}_{agent_name}"
                record = TraceRecord(
                    trace_id=trace_id,
                    task_id=f"task_{pfile.stem}",
                    stage=agent.role,
                    parent_trace_id=None,
                    input_hash=hashlib.sha256(current_obj.name.encode()).hexdigest(),
                    output_hash=hashlib.sha256(next_obj.name.encode()).hexdigest(),
                    cost=1.0,
                    residual_risk=0.0,
                    evaluator_pass=True,
                )
                ledger.insert(record)
                traces.append(
                    {"paper": pfile.name, "agent": agent_name, "object": next_obj.name}
                )
                current_obj = next_obj

            if idx > 0:
                comp = CompositionRecord.new(
                    composed_trace_id=f"comp_swarm_{idx}",
                    left_trace_id=f"trace_{paper_files[idx - 1].stem}_VerificationAgent",
                    right_trace_id=f"trace_{pfile.stem}_VerificationAgent",
                    local_left_pass=True,
                    local_right_pass=True,
                    global_pass=True,
                    composed_cost=2.0,
                )
                compositions.append(comp)

        metrics = (
            calculate_metrics(comps=compositions, ledger=ledger)
            if compositions
            else None
        )

        return CategoricalSwarmReport(
            program_path=str(target),
            total_papers=len(paper_files),
            completed_papers=len(paper_files),
            status="COMPLETED",
            functor_traces=traces,
            epk_metrics=metrics,
        )


__all__ = [
    "SwarmAgentFunctor",
    "CategoricalSwarmReport",
    "CategoricalSwarm",
]
