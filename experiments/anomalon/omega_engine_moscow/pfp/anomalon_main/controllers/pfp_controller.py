"""Proposal Fidelity Protocol (PFP) Clean Architecture Controller.

Exposes primary interface for driving PFP operations across stages, gates, demos,
rewriting, and contract audits.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Dict, List, Optional

from ..domain.contracts.contracts import ContractAuditReceipt
from ..domain.stages.demos import DemoRunReceipt
from ..domain.contracts.gates import GateReceipt
from ..domain.normal_forms import NormalFormVerificationReceipt
from ..domain.ports.pfp_ports import (
    PfpDemoRunnerPort,
    PfpGateEvaluatorPort,
    PfpLlmProviderPort,
    PfpSolverPort,
    PfpStoragePort,
)
from ..domain.prompts.prompts import PromptPacket
from ..domain.shared_kernel.result import DomainError, Result
from ..domain.rewriting.rewrites import RewriteReceipt, RewriteRequest
from ..use_cases.assemble_prompt import AssemblePromptUseCase
from ..use_cases.evaluate_gates import EvaluateWolandGatesUseCase
from ..use_cases.execute_stage_pipeline import (
    ExecuteStagePipelineUseCase,
    PipelineExecutionReceipt,
)
from ..use_cases.rewrite_prompt import RewritePromptUseCase
from ..use_cases.run_demo import RunDemoUseCase
from ..use_cases.verify_contracts import VerifyPfpContractsUseCase


class PfpController:
    """Primary Controller for Proposal Fidelity Protocol operations.

    Orchestrates application use cases with injected infrastructure adapters,
    returning typed ROP Result objects.
    """

    def __init__(
        self,
        storage: Optional[PfpStoragePort] = None,
        provider: Optional[PfpLlmProviderPort] = None,
        gate_evaluator: Optional[PfpGateEvaluatorPort] = None,
        solver: Optional[PfpSolverPort] = None,
        demo_runner: Optional[PfpDemoRunnerPort] = None,
        pipeline_runner: Optional[Any] = None,
    ) -> None:
        if (
            storage is None
            or provider is None
            or gate_evaluator is None
            or solver is None
            or demo_runner is None
            or pipeline_runner is None
        ):
            from ..entrypoints.composition_root import (
                create_default_demo_runner,
                create_default_gate_evaluator,
                create_default_pfp_provider,
                create_default_pfp_solver,
                create_default_pfp_storage,
                create_default_pipeline_runner,
            )

            self.storage = storage or create_default_pfp_storage()
            self.provider = provider or create_default_pfp_provider()
            self.gate_evaluator = gate_evaluator or create_default_gate_evaluator()
            self.solver = solver or create_default_pfp_solver()
            self.demo_runner = demo_runner or create_default_demo_runner()
            resolved_pipeline_runner = (
                pipeline_runner or create_default_pipeline_runner()
            )
        else:
            self.storage = storage
            self.provider = provider
            self.gate_evaluator = gate_evaluator
            self.solver = solver
            self.demo_runner = demo_runner
            resolved_pipeline_runner = pipeline_runner

        self.assemble_use_case = AssemblePromptUseCase(storage=self.storage)
        catalog = self.storage if hasattr(self.storage, "get_demo") else None

        self.pipeline_use_case = ExecuteStagePipelineUseCase(
            storage=self.storage,
            provider=self.provider,
            solver=self.solver,
            catalog=catalog,
            pipeline_runner=resolved_pipeline_runner,
        )
        self.gate_use_case = EvaluateWolandGatesUseCase(gate_evaluator=self.gate_evaluator)
        self.demo_use_case = RunDemoUseCase(
            catalog=catalog,
            runner=self.demo_runner,
        )
        self.verify_use_case = VerifyPfpContractsUseCase(storage=self.storage)
        self.rewrite_use_case = RewritePromptUseCase()

    def assemble_prompt(
        self,
        demo_id: str,
        stage: int,
        seed_data: Dict[str, Any],
        template_id: str = "default_template",
    ) -> Result[PromptPacket, DomainError]:
        return self.assemble_use_case.assemble(
            demo_id=demo_id,
            stage=stage,
            seed_data=seed_data,
            template_id=template_id,
        )

    def execute_pipeline(
        self,
        demo_id: str,
        initial_seed: Dict[str, Any],
    ) -> Result[PipelineExecutionReceipt, DomainError]:
        return self.pipeline_use_case.run_pipeline(
            demo_id=demo_id,
            initial_seed=initial_seed,
        )

    def evaluate_gates(
        self,
        candidate_id: str,
        candidate_state: Dict[str, Any],
    ) -> Result[GateReceipt, DomainError]:
        return self.gate_use_case.evaluate(
            candidate_id=candidate_id,
            candidate_state=candidate_state,
        )

    def run_demo(self, demo_id: str) -> Result[DemoRunReceipt, DomainError]:
        return self.demo_use_case.run_by_id(demo_id=demo_id)

    def verify_normal_forms(self) -> Result[List[NormalFormVerificationReceipt], DomainError]:
        return self.verify_use_case.verify_all_normal_forms()

    def verify_contracts(self) -> Result[List[ContractAuditReceipt], DomainError]:
        return self.verify_use_case.verify_all()

    def verify_contract(self, contract_id: str) -> Result[ContractAuditReceipt, DomainError]:
        return self.verify_use_case.verify_contract(contract_id)

    def rewrite_prompt(self, request: RewriteRequest) -> Result[RewriteReceipt, DomainError]:
        return self.rewrite_use_case.rewrite(request)
