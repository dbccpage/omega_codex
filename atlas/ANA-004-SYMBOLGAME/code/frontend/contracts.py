"""Python bindings of the engine's wire contracts.

The Rust types are the authority (`sg schema`). These models only refuse bad
input early; `tests/integration/test_contract_correspondence.py` checks them
against the schema the engine emits. No game rule lives here.
"""
from __future__ import annotations

from typing import Annotated, Any, Literal, Union

from pydantic import BaseModel, ConfigDict, Field

RATIONAL = r"^(0|-?[1-9][0-9]*(/[1-9][0-9]*)?)$"
Rat = Annotated[str, Field(pattern=RATIONAL, max_length=8300)]


class Wire(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, frozen=True)


class Edge(Wire):
    u: str
    v: str
    weight: Rat


class ProblemSpec(Wire):
    schema_: str = Field(alias="schema")
    problem_id: str
    vertices: list[str]
    edges: list[Edge]
    claims: list[Rat]


class Cut(Wire):
    op: Literal["cut"]
    section: list[Rat]


class VerifyZero(Wire):
    op: Literal["verify_zero"]


class VerifyDual(Wire):
    op: Literal["verify_dual"]
    dual: list[Rat]


class Retract(Wire):
    op: Literal["retract"]
    target_event_id: str


class Assert(Wire):
    op: Literal["assert"]
    edge_index: int = Field(ge=0, le=2**32 - 1)
    claim: Rat


Move = Annotated[Union[Cut, VerifyZero, VerifyDual, Retract, Assert], Field(discriminator="op")]


class Proposal(Wire):
    schema_: str = Field(alias="schema")
    proposer_id: str
    problem_digest: str
    parent_state_digest: str
    move: Move
    claimed_post_state_digest: str
    claimed_defect: str | None = None
    rationale: str = ""


def dump(model: BaseModel) -> dict[str, Any]:
    return model.model_dump(mode="json", by_alias=True)


class ContractDescriptor(BaseModel):
    """The one model for the legacy `*.contract.yaml` documents.

    It replaces 181 generated modules that each declared this same open shape.
    Unknown keys stay allowed here because those documents carry free-form
    sections; this model describes them and never admits a game move.
    """

    model_config = ConfigDict(extra="allow")

    schema_version: str
    contract_id: str | None = None
    title: str | None = None
    kind: str | None = None
    status: str | None = None
    layer: str | int | None = None
    crate: str | None = None
    module: str | None = None
    file: str | None = None
    rust_binding: dict[str, Any] | None = None
    symbols: list[str] | None = None
    owns: list[str] | None = None
    relationships: dict[str, Any] | None = None
