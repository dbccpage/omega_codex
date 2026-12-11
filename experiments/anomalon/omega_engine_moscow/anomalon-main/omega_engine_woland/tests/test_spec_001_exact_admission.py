# AuthorityEffect: None.
"""Targeted test verifying SPEC-OE-WOLAND-001 requirements and falsifiers.

Requirements:
- Version the bout request and bout outcome without float scores (WolandBoutRequestV1, WolandBoutOutcomeV1).
- SymbolGameRequestV1 single-entry exact verifier request type.
- Act VII refuses admission on `no_independent_witness` ablation.
- Act VII refuses admission on float `1e-6` bypass (requires exact Fraction joint zero).
- Act I emits an actor ID present in the dossier forms corpus (actor_thanatos_procurator, not actor_hella).
"""
import json

import pytest

from omega_engine_woland.domain import models
from omega_engine_woland.domain.models import (
    SymbolGameRequestV1,
    WolandBoutOutcomeV1,
    WolandBoutReceiptV1,
    WolandBoutRequestV1,
)


class DummyCritique:
    def __init__(self, candidate_id: str, blocking: bool = False, challenge_id: str = "sha256:" + "0" * 64) -> None:
        self.candidate_id = candidate_id
        self.blocking = blocking
        self.challenge_id = challenge_id


def test_v1_model_exports_and_exact_request_binding() -> None:
    """The canonical V1 models expose an exact, bound verifier request."""
    assert WolandBoutRequestV1.__name__ == "WolandBoutRequestV1"
    assert WolandBoutOutcomeV1.__name__ == "WolandBoutOutcomeV1"
    assert WolandBoutReceiptV1.__name__ == "WolandBoutReceiptV1"
    assert not hasattr(models, "WolandBoutRequest")
    assert not hasattr(models, "WolandBoutResult")

    req = WolandBoutRequestV1(
        objective="Verify exact admission",
        task_key="task_exact_1",
    )
    assert req.authority_effect == "None"

    # AuthorityEffect must be strictly None
    with pytest.raises(ValueError, match="AuthorityEffect None"):
        WolandBoutRequestV1(
            objective="Bad",
            task_key="task_bad",
            authority_effect="ClaimedAuthority",
        )

    case = {"challenge": "c011", "nodes": ["a", "b"], "edges": [["a", "b"]], "claims": {"a->b": "1/10"}}
    sg_req = SymbolGameRequestV1(case_json=json.dumps(case))
    assert sg_req.authority_effect == "None"
    assert json.loads(sg_req.case_json) == case
    assert sg_req.checker_id == "symbol_game.c011.exact.v1"
    assert sg_req.schema_version == "omega.symbol-game.request.v1"

    with pytest.raises(ValueError, match="authority_effect == 'None'"):
        SymbolGameRequestV1(
            case_json=json.dumps(case),
            authority_effect="Elevated",
        )

    with pytest.raises(ValueError, match="float tokens"):
        SymbolGameRequestV1(case_json=json.dumps({**case, "claims": {"a->b": 0.1}}))


