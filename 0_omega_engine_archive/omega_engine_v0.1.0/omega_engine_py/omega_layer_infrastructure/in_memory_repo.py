import threading
from typing import List
from omega_layer_applications import (
    ContractRepository,
    ContractId,
    ObservedPerformanceTrace,
)


class InMemoryContractRepository(ContractRepository):
    def __init__(self) -> None:
        self._traces: List[ObservedPerformanceTrace] = []
        self._lock = threading.Lock()

    def save_trace(self, trace: ObservedPerformanceTrace) -> None:
        with self._lock:
            self._traces.append(trace)

    def traces_for(self, contract: ContractId) -> List[ObservedPerformanceTrace]:
        with self._lock:
            return [t for t in self._traces if t.contract == contract]
