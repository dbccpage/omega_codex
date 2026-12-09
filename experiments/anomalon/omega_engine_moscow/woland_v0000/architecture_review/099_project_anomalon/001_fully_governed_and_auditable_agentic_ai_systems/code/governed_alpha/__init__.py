"""
governed_alpha: the GAP-007 governed perimeter run through the GAP-006 Alpha Engine.

Proposal cannot change state. Evaluation cannot authorize. Authorization is a
recorded single-use license bound to one evaluation digest, and a denial writes
nothing. GAP-006 ``alpha_engine`` is loaded from its sibling package by file path
(see ``_alpha.py``); PO-002 compositional-assurance evidence gates promotion.

AuthorityEffect: None.
"""

from governed_alpha._alpha import ALPHA_ROOT, load_alpha_engine
from governed_alpha.pipeline import (
    DDA_ALPHABET,
    DECLARATION_ORDER,
    LOCAL_GREEN,
    Authorizer,
    BridgeLicense,
    Commit,
    Evaluation,
    GovernedAlphaPipeline,
    ProposalRecord,
    Verdict,
    certify_gates,
    gates,
    parse_step_cost,
    required_scope,
    solver_witness,
)
from governed_alpha.tape import AnchoredTape, TapeEntry, genesis_hash, verify_entries

__all__ = [
    "ALPHA_ROOT",
    "load_alpha_engine",
    "DDA_ALPHABET",
    "DECLARATION_ORDER",
    "LOCAL_GREEN",
    "Authorizer",
    "BridgeLicense",
    "Commit",
    "Evaluation",
    "GovernedAlphaPipeline",
    "ProposalRecord",
    "Verdict",
    "certify_gates",
    "gates",
    "parse_step_cost",
    "required_scope",
    "solver_witness",
    "AnchoredTape",
    "TapeEntry",
    "genesis_hash",
    "verify_entries",
]
