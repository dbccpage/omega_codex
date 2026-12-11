from .operad_domain_error import OperadDomainError


class OperationConflictError(OperadDomainError):
    def __init__(self, message: str) -> None:
        super().__init__("OPERATION_DECLARATION_CONFLICT", message)
