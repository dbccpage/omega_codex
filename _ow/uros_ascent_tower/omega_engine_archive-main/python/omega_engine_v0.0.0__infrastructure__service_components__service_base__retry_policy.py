"""
--- yaml
title: retry_policy
file_name: retry_policy.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/service_base/retry_policy.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Retry policies for pipeline engines.

Provides exponential backoff and retry limit logic.
"""

from dataclasses import dataclass
from datetime import datetime, timedelta
from typing import Callable


def exponential_backoff(
    retry_count: int,
    base_minutes: int = 5,
    max_minutes: int = 60,
) -> timedelta:
    """
    Calculate exponential backoff delay.

    Args:
        retry_count: Number of previous retries (0 = first retry)
        base_minutes: Base delay in minutes
        max_minutes: Maximum delay cap

    Returns:
        Delay duration before next retry

    Example:
        retry_count=0 → 5 minutes
        retry_count=1 → 10 minutes
        retry_count=2 → 20 minutes
        retry_count=3 → 40 minutes (capped at 60)
    """
    delay_minutes = min(base_minutes * (2**retry_count), max_minutes)
    return timedelta(minutes=delay_minutes)


def linear_backoff(
    retry_count: int,
    base_minutes: int = 5,
    max_minutes: int = 60,
) -> timedelta:
    """
    Calculate linear backoff delay.

    Args:
        retry_count: Number of previous retries
        base_minutes: Delay increment per retry
        max_minutes: Maximum delay cap

    Returns:
        Delay duration before next retry

    Example:
        retry_count=0 → 5 minutes
        retry_count=1 → 10 minutes
        retry_count=2 → 15 minutes
    """
    delay_minutes = min(base_minutes * (retry_count + 1), max_minutes)
    return timedelta(minutes=delay_minutes)


@dataclass
class RetryPolicy:
    """
    Configuration for retry behavior.

    Attributes:
        max_retries: Maximum number of retry attempts
        backoff_fn: Function to calculate delay from retry count
        requeue_condition: SQL WHERE clause for requeue eligibility
    """

    max_retries: int = 3
    backoff_fn: Callable[[int], timedelta] = exponential_backoff

    def should_retry(self, retry_count: int) -> bool:
        """
        Check if another retry is allowed.

        Args:
            retry_count: Current retry count

        Returns:
            True if retry is allowed
        """
        return retry_count < self.max_retries

    def get_delay(self, retry_count: int) -> timedelta:
        """
        Get delay before next retry.

        Args:
            retry_count: Current retry count

        Returns:
            Delay duration
        """
        return self.backoff_fn(retry_count)

    def is_ready_for_retry(
        self,
        retry_count: int,
        last_error_at: datetime | None,
    ) -> bool:
        """
        Check if job is ready for retry (past backoff period).

        Args:
            retry_count: Current retry count
            last_error_at: Timestamp of last error

        Returns:
            True if job can be retried now
        """
        if not self.should_retry(retry_count):
            return False

        if last_error_at is None:
            return True

        delay = self.get_delay(retry_count)
        retry_after = last_error_at + delay
        return datetime.now(last_error_at.tzinfo) >= retry_after

    def get_requeue_sql(
        self,
        table_name: str,
        status_column: str = "status",
        error_status: str = "error",
        pending_status: str = "pending",
    ) -> str:
        """
        Generate SQL to requeue eligible failed jobs.

        Args:
            table_name: Table to update
            status_column: Name of status column
            error_status: Status value for errors
            pending_status: Status value for pending

        Returns:
            SQL UPDATE statement
        """
        return f"""
            UPDATE {table_name}
            SET {status_column} = '{pending_status}',
                last_error_at = NULL
            WHERE {status_column} = '{error_status}'
              AND retry_count < {self.max_retries}
              AND last_error_at < NOW() - (retry_count * INTERVAL '5 minutes')
        """


# Default policy instance
DEFAULT_RETRY_POLICY = RetryPolicy(max_retries=3)
