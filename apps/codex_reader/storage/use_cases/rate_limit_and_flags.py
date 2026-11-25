"""Use cases for Redis sliding-window rate limiting and Global Config feature flags."""

from __future__ import annotations

from ..domain.models import FeatureFlag, RateLimitResult, StorageError, StorageErrorCode
from ..domain.ports import CacheAndRateLimitPort, FeatureFlagsPort
from ..domain.result import Err, Result


class CheckRateLimitUseCase:
    def __init__(self, cache: CacheAndRateLimitPort) -> None:
        self._cache = cache

    def execute(
        self, subject_key: str, limit: int = 60, window_seconds: int = 60
    ) -> Result[RateLimitResult, StorageError]:
        if limit <= 0 or window_seconds <= 0:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "limit and window_seconds must be > 0"))
        res = self._cache.check_rate_limit(subject_key.strip(), limit=limit, window_seconds=window_seconds)
        if res.is_err():
            return res
        if not res.value.allowed:
            return Err(StorageError(StorageErrorCode.RATE_LIMITED, f"Rate limit exceeded for {subject_key}"))
        return res


class EvaluateFeatureFlagUseCase:
    def __init__(self, flags: FeatureFlagsPort) -> None:
        self._flags = flags

    def execute(self, key: str, default: object = None) -> Result[FeatureFlag, StorageError]:
        cleaned = key.strip()
        if not cleaned:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "Feature flag key cannot be empty"))
        return self._flags.get_flag(cleaned, default=default)
