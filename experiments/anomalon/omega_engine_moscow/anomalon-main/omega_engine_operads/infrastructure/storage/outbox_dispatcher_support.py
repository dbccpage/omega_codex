from __future__ import annotations

import logging
import math
import time
from dataclasses import dataclass
from typing import Callable, Dict, List
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.errors.domain_errors import OeopDomainError
from .sqlite_unit_of_work import SqliteUnitOfWork

logger = logging.getLogger(__name__)
Subscriber = Callable[[dict], None | Result[object, OeopDomainError]]


def _invoke_subscriber(handler: Subscriber, message: dict) -> None:
    outcome = handler(message)
    if isinstance(outcome, Err):
        raise RuntimeError(str(outcome.unwrap_err()))
    if outcome is not None and (not isinstance(outcome, Ok)):
        raise TypeError("Subscriber must return None, Ok or Err")
