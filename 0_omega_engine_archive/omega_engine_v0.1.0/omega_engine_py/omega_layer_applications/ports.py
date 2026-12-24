from abc import ABC, abstractmethod
from typing import List, Optional
from omega_business_contracts import ContractId, ObservedPerformanceTrace


class ContractRepository(ABC):
    @abstractmethod
    def save_trace(self, trace: ObservedPerformanceTrace) -> None:
        pass

    @abstractmethod
    def traces_for(self, contract: ContractId) -> List[ObservedPerformanceTrace]:
        pass


class EventLedger(ABC):
    @abstractmethod
    def record(self, event: str) -> None:
        pass


class LlmPort(ABC):
    @abstractmethod
    def complete(self, prompt: str) -> str:
        pass


class DocumentStorage(ABC):
    @abstractmethod
    def put(self, key: str, bytes_data: bytes) -> None:
        pass

    @abstractmethod
    def get(self, key: str) -> Optional[bytes]:
        pass
