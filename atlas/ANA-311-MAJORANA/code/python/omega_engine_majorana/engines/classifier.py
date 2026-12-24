# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

"""End-to-end residual classifier: residual -> terminal + certificate.

``terminalize()`` already decides the three-way split correctly. This module
*refines* it -- it does not re-derive it -- by adding the cohomology data that
a ``ClosedResidual`` needs before it can be called a named logical error::

    d1 . d0 != 0, or bad shape          -> RepresentationInvalid
    r in im d0                          -> Exact
    d1 r != 0                           -> OpenObstruction
    closed, non-exact, Phi_1 capped     -> ClosedResidual   (honest fallback)
    closed, non-exact, Phi_1 certified  -> TypedHarmonic    (class + witness)

`TypedHarmonic` strictly dominates `ClosedResidual`; it is not a rename. When
the l1 search hits its budget the terminal degrades, so the pipeline never
asserts a minimum it did not compute.

Every certificate carries ``AuthorityEffect: None``.
"""

from __future__ import annotations

from typing import Any

from omega_engine_majorana.carriers.parity_carrier import MajoranaParityCarrier
from omega_engine_majorana.core.gf2_matrix import GF2Matrix
from omega_engine_majorana.engines.harmonic import (
    DEFAULT_BUDGET,
    class_coordinates,
    h1_basis,
    l1_harmonic_projection,
)
from omega_engine_majorana.engines.terminalizer import terminalize

#: Every terminal the classifier can emit.
TERMINALS: tuple[str, ...] = (
    "Exact",
    "ClosedResidual",
    "OpenObstruction",
    "TypedHarmonic",
    "RepresentationInvalid",
)

#: Physical reading of each terminal, carried into the certificate.
TERMINAL_READINGS: dict[str, str] = {
    "Exact": "pure gauge: an MZM reference-frame relabelling; no defect",
    "OpenObstruction": (
        "an island parity constraint is violated; a localized "
        "violated declared island parity relation, named by the coherence witness; "
        "physical cause UNDETERMINED"
    ),
    "ClosedResidual": (
        "consistent with every island constraint but not gauge: a logical "
        "parity error whose minimum weight was not certified"
    ),
    "TypedHarmonic": (
        "a logical parity error, identified in the H^1 basis, with a "
        "certified minimum-weight witness"
    ),
    "RepresentationInvalid": "the declared carrier is not a cochain complex",
}


def _class_id(coordinates: list[int] | None) -> str | None:
    if coordinates is None:
        return None
    return "h1:" + "".join(str(bit) for bit in coordinates)


def _empty_cohomology_fields() -> dict[str, Any]:
    return {
        "class_coordinates": None,
        "class_id": None,
        "phi1_weight": None,
        "phi1_exact": None,
        "phi1_representative": None,
        "phi1_alpha": None,
        "phi1_searched": None,
        "phi1_coset_size": None,
        "phi1_verified": None,
    }


def classify(
    d0: list[list[int]],
    d1: list[list[int]],
    residual: list[int],
    budget: int = DEFAULT_BUDGET,
) -> dict[str, Any]:
    """Classify ``residual`` against the complex ``d0, d1``.

    Returns a certificate dict. ``budget`` caps the l1 coset search; exceeding
    it degrades `TypedHarmonic` to `ClosedResidual` rather than guessing.
    """
    base = terminalize(d0, d1, residual)
    certificate: dict[str, Any] = {
        **base,
        **_empty_cohomology_fields(),
        "dim_h1": None,
        "authority_effect": "None",
    }

    status = base["terminal_status"]
    if status == "RepresentationInvalid":
        certificate["terminal_reading"] = TERMINAL_READINGS[status]
        return certificate

    basis = h1_basis(d0, d1)
    certificate["dim_h1"] = basis.dim

    normalized = [x % 2 for x in residual]
    # None for an OpenObstruction: it lies outside ker d1, so it is in no
    # cohomology class. Phi_1 is still defined and still informative there --
    # it is the weight left after the best MZM reference-frame choice.
    coordinates = class_coordinates(basis, normalized)
    projection = l1_harmonic_projection(d0, normalized, budget=budget)

    # Self-check: the reported witness really does produce the representative.
    image = GF2Matrix(d0).mat_vec_mul(projection.alpha)
    verified = [
        a ^ b for a, b in zip(normalized, image)
    ] == projection.representative

    certificate.update(
        {
            "class_coordinates": coordinates,
            "class_id": _class_id(coordinates),
            "phi1_weight": projection.weight,
            "phi1_exact": projection.exact,
            "phi1_representative": projection.representative,
            "phi1_alpha": projection.alpha,
            "phi1_searched": projection.searched,
            "phi1_coset_size": projection.coset_size,
            "phi1_verified": verified,
        }
    )

    if status == "ClosedResidual" and projection.exact and coordinates is not None:
        certificate["terminal_status"] = "TypedHarmonic"
        certificate["reason"] = (
            f"nontrivial class {_class_id(coordinates)} in H^1 "
            f"(dim {basis.dim}); l1-minimal weight {projection.weight} certified"
        )
        certificate["algebraic_class_id"] = (
            f"typed-harmonic:{_class_id(coordinates)}:w{projection.weight}"
        )

    certificate["terminal_reading"] = TERMINAL_READINGS[
        certificate["terminal_status"]
    ]
    return certificate


def classify_carrier(
    carrier: MajoranaParityCarrier,
    budget: int = DEFAULT_BUDGET,
) -> dict[str, Any]:
    """Classify a carrier's own declared residual."""
    return classify(carrier.D0, carrier.D1, carrier.residual, budget=budget)
