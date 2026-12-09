"""Install the gate catalog before operations tests iterate it.

Production callers install the catalog themselves. This file is not on that path.
"""

from __future__ import annotations

from anomalon.omega_engine.operations.domain.cicd.disk_binding import install_disk_ports
from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
    FilesystemByteReader,
    FilesystemTextReader,
    FilesystemTextWriter,
)
from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
    ensure_gate_catalog,
)

ensure_gate_catalog()
install_disk_ports(
    reader=FilesystemTextReader(),
    writer=FilesystemTextWriter(),
    byte_reader=FilesystemByteReader(),
)
