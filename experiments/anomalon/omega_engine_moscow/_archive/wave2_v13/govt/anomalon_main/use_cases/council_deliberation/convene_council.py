"""Application Service: Convene Council Deliberation Session.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier


def convene_council_session(session_id: str, council_name: str, topic: str) -> Result[DeliberationSession, DomainInvariantError]:
    """Convene a new council deliberation session returning Result."""
    try:
        ident = Identifier(session_id)
        return Ok(DeliberationSession(id=ident, council_name=council_name, topic=topic))
    except DomainInvariantError as e:
        return Err(e)
