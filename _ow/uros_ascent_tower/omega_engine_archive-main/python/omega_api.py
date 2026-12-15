from typing import Any


class Router:
    def __init__(self, service: Any) -> None:
        self.service = service

    def handle_request(self, path: str) -> str:
        if path == "/healthz":
            return "ok"
        raise ValueError(f"Unknown path {path}")


def app(service: Any) -> Router:
    return Router(service)


def build_default_app() -> Router:
    from omega_layer_infrastructure import InMemoryContractRepository
    from omega_layer_applications import ContractAppService

    repo = InMemoryContractRepository()
    service = ContractAppService(repo)
    return app(service)
