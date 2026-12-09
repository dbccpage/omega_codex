"""File allowlist for the tautology scan.

The domain port stays unbound until this module registers the store.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Union

from anomalon.omega_engine.operations.domain.cicd.ports import (
    TautologyAllowlistStorePort,
    register_tautology_allowlist_store,
)


class DefaultFileTautologyAllowlistStore:
    """Standard file-backed store for the tautology scan allowlist."""

    def read_allowlist(self, path: Union[str, Path]) -> dict:
        target = Path(path)
        if not target.exists():
            return {}
        with open(target, encoding="utf-8") as handle:
            raw = json.load(handle).get("allow", {})
        return raw if isinstance(raw, dict) else {key: 1 for key in raw}

    def write_allowlist(self, path: Union[str, Path], allowlist_data: dict) -> None:
        target = Path(path)
        with open(target, "w", encoding="utf-8") as handle:
            json.dump(allowlist_data, handle, indent=2)


def bind_tautology_allowlist_store() -> TautologyAllowlistStorePort:
    """Register the file store. The domain does not construct it."""
    store = DefaultFileTautologyAllowlistStore()
    register_tautology_allowlist_store(store)
    return store


def run_tautology_scan(argv: list[str] | None = None) -> int:
    """Bind the allowlist store and the disk reader, then run the domain scan."""
    from anomalon.omega_engine.operations.domain.cicd.disk_binding import install_disk_ports
    from anomalon.omega_engine.operations.domain.cicd.tautology_scan import main as domain_main
    from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
        FilesystemByteReader,
        FilesystemTextReader,
        FilesystemTextWriter,
    )

    install_disk_ports(
        reader=FilesystemTextReader(),
        writer=FilesystemTextWriter(),
        byte_reader=FilesystemByteReader(),
    )
    bind_tautology_allowlist_store()
    return domain_main(sys.argv if argv is None else argv)


if __name__ == "__main__":
    sys.exit(run_tautology_scan())


__all__ = [
    "DefaultFileTautologyAllowlistStore",
    "bind_tautology_allowlist_store",
    "run_tautology_scan",
]
