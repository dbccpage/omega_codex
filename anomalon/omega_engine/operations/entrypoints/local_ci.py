"""Composition root for the strict local-CI host application.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/entrypoints (EPIC-OE-OECICD)
Claim: urn:omega:operations:entrypoints:local_ci:v1
Scope fence: Binds atomic receipt persistence and invokes the local-CI host; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Sequence

from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_host import (
    main as run_local_ci,
)
from anomalon.omega_engine.operations.infrastructure.cicd.storage import (
    write_local_ci_receipt_atomic,
)


def main(argv: Sequence[str] | None = None) -> int:
    """Bind the filesystem receipt sink and run the application service."""

    return run_local_ci(argv, receipt_writer=write_local_ci_receipt_atomic)


if __name__ == "__main__":
    raise SystemExit(main())
