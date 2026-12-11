from __future__ import annotations

import logging
import math
import time
from dataclasses import dataclass
from typing import Callable, Dict, List
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.errors.domain_errors import OeopDomainError
from .sqlite_unit_of_work import SqliteUnitOfWork
from .outbox_dispatcher_support import Subscriber, _invoke_subscriber, logger


@dataclass(frozen=True, slots=True)
class DispatchReport:
    total_polled: int
    delivered_count: int
    failed_count: int
    errors: tuple[str, ...] = ()
    undeliverable_count: int = 0
