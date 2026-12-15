from omega_business_contracts import ContractId, ObservedPerformanceTrace
from .ports import ContractRepository


class ContractAppService:
    def __init__(self, repo: ContractRepository) -> None:
        self.repo = repo

    def ingest_trace(self, trace: ObservedPerformanceTrace) -> None:
        self.repo.save_trace(trace)

    def trace_count(self, contract: ContractId) -> int:
        return len(self.repo.traces_for(contract))
