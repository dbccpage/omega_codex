"""Purpose-scoped host credentials for owner responses. AuthorityEffect: None.

HMAC proves possession of a configured key, not human identity or nonrepudiation.
The host owns the principal-to-proposal mapping and durable revocation provisioning.
The lock orders revocation with admission only within this authenticator process.
"""

from __future__ import annotations

import hmac
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field
from datetime import datetime, timezone
from threading import RLock
from typing import ClassVar

from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    SignedActionOwnerResponse,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    canonical_bytes,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


@dataclass(frozen=True, slots=True)
class OwnerResponseGrant:
    grant_id: str
    principal_id: str
    session_id: str
    context_digest: Digest
    action_id: str
    proposal_command_digest: Digest
    expires_at: datetime
    key: bytes = field(repr=False)
    capability: ClassVar[str] = "RESPOND_ACTION_PROPOSAL"

    def __post_init__(self) -> None:
        try:
            for value in (self.grant_id, self.principal_id, self.session_id, self.action_id):
                require_identifier(value)
            for value in (self.context_digest, self.proposal_command_digest):
                if type(value) is not Digest or Digest.sha256(value.value) != value:
                    raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_GRANT")
            if type(self.key) is not bytes or len(self.key) < 32:
                raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_GRANT")
            if type(self.expires_at) is not datetime or self.expires_at.utcoffset() is None:
                raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_GRANT")
        except (ValueError, TypeError, DomainInvariantError) as exc:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_GRANT") from exc


class ConfiguredActionOwnerResponseAuthenticator:
    def __init__(self, grants: tuple[OwnerResponseGrant, ...], *,
                 clock: Callable[[], datetime] = lambda: datetime.now(timezone.utc)) -> None:
        if type(grants) is not tuple or any(type(grant) is not OwnerResponseGrant for grant in grants):
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE_GRANTS")
        if not callable(clock):
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_CLOCK_INVALID")
        copies = tuple(self._copy_grant(grant) for grant in grants)
        self._grants = {grant.grant_id: grant for grant in copies}
        if len(self._grants) != len(copies):
            raise DomainInvariantError("DUPLICATE_ACTION_OWNER_RESPONSE_GRANT")
        self._clock = clock
        self._revoked: set[str] = set()
        self._lock = RLock()

    @staticmethod
    def _copy_grant(grant: OwnerResponseGrant) -> OwnerResponseGrant:
        grant.__post_init__()
        return OwnerResponseGrant(grant.grant_id, grant.principal_id, grant.session_id,
            Digest.sha256(grant.context_digest.value), grant.action_id,
            Digest.sha256(grant.proposal_command_digest.value), grant.expires_at, grant.key)

    def _now(self) -> datetime:
        try:
            value = self._clock()
            if type(value) is not datetime or value.utcoffset() is None:
                raise ValueError("An aware host clock is required")
            return value
        except Exception as exc:  # An injected host clock may fail independently of the request.
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_CLOCK_INVALID") from exc

    def _verify_locked(self, response: SignedActionOwnerResponse) -> None:
        if type(response) is not SignedActionOwnerResponse:
            raise DomainInvariantError("INVALID_ACTION_OWNER_RESPONSE")
        response.__post_init__()
        grant = self._grants.get(response.grant_id)
        if grant is None or response.grant_id in self._revoked:
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_GRANT_REFUSED")
        if self._now() >= grant.expires_at:
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_GRANT_EXPIRED")
        if (response.principal_id, response.session_id, response.context_digest,
                response.action_id, response.proposal_command_digest) != (
                grant.principal_id, grant.session_id, grant.context_digest,
                grant.action_id, grant.proposal_command_digest):
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_GRANT_SCOPE_MISMATCH")
        expected = hmac.digest(grant.key, canonical_bytes(response.signing_payload()), "sha256").hex()
        if not hmac.compare_digest(expected, response.signature):
            raise DomainInvariantError("ACTION_OWNER_RESPONSE_AUTHENTICATION_FAILED")

    @contextmanager
    def authorize(self, response: SignedActionOwnerResponse) -> Iterator[None]:
        """The caller holds this context through its commit or rollback."""
        with self._lock:
            self._verify_locked(response)
            yield

    def revoke(self, grant_id: str) -> None:
        with self._lock:
            if type(grant_id) is not str or grant_id not in self._grants:
                raise DomainInvariantError("ACTION_OWNER_RESPONSE_GRANT_REFUSED")
            self._revoked.add(grant_id)
