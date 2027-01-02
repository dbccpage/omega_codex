"""Typed product frames for the products drawn from the Witnessed Difference Programme.

A frame records what a product is built from and where it stops. It is data,
not an implementation. AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Literal, get_args

import yaml
from pydantic import Field

from omega_engine_applications.wdp_products.base import FrozenModel

FRAME_SCHEMA_ID = "omega.wdp_products.frame.v1"

WDP_REFERENCE = Path("omega_engine_applications/wdp_products/reference")
WDP_SOURCE_EXCERPTS = WDP_REFERENCE / "source_excerpts.md"


ProductId = Literal["KERNEL", "P1", "P2", "P3", "P4", "P5"]
PRODUCT_IDS: tuple[ProductId, ...] = get_args(ProductId)
PRODUCT_FOLDERS: dict[ProductId, str] = {
    "KERNEL": "kernel",
    "P1": "p1_abstention_governor",
    "P2": "p2_provenance_gate",
    "P3": "p3_guard_transfer",
    "P4": "p4_observation_budget",
    "P5": "p5_claim_certification",
}
if tuple(PRODUCT_FOLDERS) != PRODUCT_IDS:
    raise RuntimeError("PRODUCT_FOLDERS must list exactly the ProductId literals, in order")


class Mechanism(FrozenModel):
    """A WDP identifier the product depends on, quoted verbatim from the manuscript."""

    wdp_id: str = Field(min_length=3)
    role: str = Field(min_length=3)


class SectionRef(FrozenModel):
    """A manuscript heading, matched against the heading line itself."""

    heading: str = Field(min_length=3)


class CodeRef(FrozenModel):
    """Preserved reference implementation. Paths are relative to WDP_REFERENCE."""

    path: str = Field(min_length=3)
    symbol: str | None = None
    role: str = Field(min_length=3)


class Fence(FrozenModel):
    """A claim the product must not make, with the manuscript id that refuses it."""

    wdp_id: str | None = None
    text: str = Field(min_length=3)


class Obligation(FrozenModel):
    """An open obligation the product inherits, with the manuscript id that records it."""

    wdp_id: str | None = None
    text: str = Field(min_length=3)


class ProductFrame(FrozenModel):
    schema_id: Literal["omega.wdp_products.frame.v1"]
    product_id: ProductId
    name: str = Field(min_length=3)
    one_line: str = Field(min_length=10)
    stage: Literal["frame", "withdrawn"]
    authority_effect: Literal["None"]
    depends_on: tuple[ProductId, ...] = ()
    mechanisms: tuple[Mechanism, ...] = Field(min_length=1)
    wdp_sections: tuple[SectionRef, ...] = Field(min_length=1)
    reference_code: tuple[CodeRef, ...] = ()
    contracts_module: str = Field(min_length=3)
    buyer: tuple[str, ...] = Field(min_length=1)
    wedge: str = Field(min_length=10)
    defensibility: str = Field(min_length=10)
    risks: tuple[str, ...] = Field(min_length=1)
    kill_conditions: tuple[str, ...] = Field(min_length=1)
    fences: tuple[Fence, ...] = Field(min_length=1)
    open_obligations: tuple[Obligation, ...] = ()
    review_corrections: tuple[str, ...] = ()
    next_steps: tuple[str, ...] = Field(min_length=1)


def frame_path(package_root: Path, product_id: ProductId) -> Path:
    return package_root / PRODUCT_FOLDERS[product_id] / "frame.yaml"


def load_frame(path: Path) -> ProductFrame:
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    return ProductFrame.model_validate(data, strict=False)


def load_all_frames(package_root: Path | None = None) -> dict[ProductId, ProductFrame]:
    root = package_root if package_root is not None else Path(__file__).resolve().parent
    return {pid: load_frame(frame_path(root, pid)) for pid in PRODUCT_IDS}


OFFERED_PRODUCT_IDS: tuple[ProductId, ...] = ("KERNEL", "P1")


def load_offered_frames(package_root: Path | None = None) -> dict[ProductId, ProductFrame]:
    """Frames still offered as products. Withdrawn frames stay on disk and are not offered."""
    offered = {
        pid: frame
        for pid, frame in load_all_frames(package_root).items()
        if frame.stage == "frame"
    }
    if tuple(offered) != OFFERED_PRODUCT_IDS:
        raise RuntimeError("offered frames must be KERNEL and P1, in that order")
    return offered


ProductFrame.model_rebuild()
