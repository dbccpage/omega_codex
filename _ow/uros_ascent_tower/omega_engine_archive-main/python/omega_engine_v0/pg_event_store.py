"""
--- yaml
title: pg_event_store
file_name: pg_event_store.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/events/pg_event_store.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Re-export from anomalon_kernel.infrastructure.persistence."""

from anomalon_kernel.infrastructure.persistence.pg_event_store import PgEventStore

__all__ = ["PgEventStore"]
