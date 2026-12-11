"""Controllers & API Facades for OEWAS V3."""

__all__ = [
    "CompileCatalogRequest",
    "CompileLicensedTermRequest",
    "CompileProjectionRequest",
    "OeopApiV3",
    "ValidateWorkflowsRequest",
    "VerifyCatalogRequest",
    "WorkflowEdgeWire",
    "WorkflowNodeWire",
    "create_oeop_router",
]

_WIRE_DTO_NAMES = frozenset(
    {
        "CompileCatalogRequest",
        "CompileLicensedTermRequest",
        "CompileProjectionRequest",
        "ValidateWorkflowsRequest",
        "VerifyCatalogRequest",
        "WorkflowEdgeWire",
        "WorkflowNodeWire",
    }
)


def __getattr__(name: str):
    """Load controller facades, wire DTOs, and the FastAPI router on demand."""
    if name == "OeopApiV3":
        from .python_facade import OeopApiV3

        return OeopApiV3
    if name in _WIRE_DTO_NAMES:
        from . import wire_dtos

        return getattr(wire_dtos, name)
    if name == "create_oeop_router":
        from .router import create_oeop_router

        return create_oeop_router
    raise AttributeError(name)
