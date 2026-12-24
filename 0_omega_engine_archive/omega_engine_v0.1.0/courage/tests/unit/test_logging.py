"""Unit tests for anomalon_kernel.courage.infrastructure.logging."""

from __future__ import annotations

from unittest.mock import MagicMock

import pytest
import structlog
import structlog.contextvars

import anomalon_kernel.courage.infrastructure.logging as log_mod
from anomalon_kernel.courage.infrastructure.logging import (
    ConvergenceError,
    NumericalError,
    ValidationError,
    configure_logging,
    get_logger,
    log_execution,
    set_context,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


@pytest.fixture(autouse=True)
def _reset_configured(monkeypatch):
    """Reset the module-level _CONFIGURED flag before each test so that
    configure_logging can be exercised fresh.  Also clear any lingering
    structlog context vars from previous tests."""
    monkeypatch.setattr(log_mod, "_CONFIGURED", False)
    structlog.contextvars.clear_contextvars()
    yield
    structlog.contextvars.clear_contextvars()


# ---------------------------------------------------------------------------
# get_logger
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_get_logger_returns_bound_logger():
    """get_logger() must return a structlog BoundLogger (or proxy)."""
    logger = get_logger("test.module")
    # structlog.get_logger returns a BoundLoggerLazyProxy which wraps
    # stdlib.BoundLogger.  Both expose the standard logging methods.
    assert hasattr(logger, "info")
    assert hasattr(logger, "warning")
    assert hasattr(logger, "error")
    assert hasattr(logger, "debug")
    # Verify it is a structlog wrapper, not a plain stdlib logger.
    # structlog.get_logger returns a BoundLoggerLazyProxy (internal path
    # structlog._config.BoundLoggerLazyProxy) which delegates to
    # stdlib.BoundLogger.  Accept either type.
    type_name = type(logger).__name__
    assert type_name in ("BoundLogger", "BoundLoggerLazyProxy"), (
        f"Expected a structlog bound logger type, got {type_name}"
    )


@pytest.mark.unit
def test_get_logger_auto_configures(monkeypatch):
    """Calling get_logger before configure_logging must not crash and must
    silently trigger auto-configuration."""
    monkeypatch.setattr(log_mod, "_CONFIGURED", False)
    # Should not raise
    logger = get_logger("test.auto_configure")
    assert logger is not None
    # After the call, _CONFIGURED should have been flipped to True
    assert log_mod._CONFIGURED is True


# ---------------------------------------------------------------------------
# configure_logging
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_configure_logging_idempotent(monkeypatch):
    """Calling configure_logging twice must not raise; _CONFIGURED stays True."""
    monkeypatch.setattr(log_mod, "_CONFIGURED", False)

    configure_logging(level="DEBUG", json_output=False, dev_mode=True)
    assert log_mod._CONFIGURED is True

    # Second call should be a silent no-op
    configure_logging(level="WARNING", json_output=True, dev_mode=False)
    assert log_mod._CONFIGURED is True


# ---------------------------------------------------------------------------
# set_context
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_set_context_adds_vars():
    """Context vars passed to set_context must be visible via
    structlog.contextvars.get_contextvars() inside the with-block."""
    with set_context(session_id="abc123", user_id=42):
        ctx = structlog.contextvars.get_contextvars()
        assert ctx["session_id"] == "abc123"
        assert ctx["user_id"] == 42


@pytest.mark.unit
def test_set_context_clears_on_exit():
    """After the set_context with-block exits, context vars must be cleared."""
    with set_context(trace_id="xyz"):
        # Sanity check: var is present inside the block
        assert "trace_id" in structlog.contextvars.get_contextvars()

    ctx_after = structlog.contextvars.get_contextvars()
    assert "trace_id" not in ctx_after


# ---------------------------------------------------------------------------
# log_execution
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_log_execution_success():
    """On a successful block, log_execution must emit start and complete
    events without raising."""
    mock_logger = MagicMock()
    # The default level is "info", so getattr(logger, "info") is used.
    mock_logger.info = MagicMock()
    mock_logger.error = MagicMock()

    with log_execution(mock_logger, "my_operation", level="info", module="test"):
        pass  # successful operation

    # Should have called info at least twice (start + complete)
    assert mock_logger.info.call_count == 2

    # First call: start event
    start_call = mock_logger.info.call_args_list[0]
    assert start_call[0][0] == "my_operation_start"

    # Second call: complete event
    complete_call = mock_logger.info.call_args_list[1]
    assert complete_call[0][0] == "my_operation_complete"
    assert complete_call[1]["status"] == "success"
    assert "elapsed_seconds" in complete_call[1]

    # error should NOT have been called
    mock_logger.error.assert_not_called()


@pytest.mark.unit
def test_log_execution_failure():
    """On failure, log_execution must emit the start event, then the failed
    event via logger.error, and re-raise the original exception."""
    mock_logger = MagicMock()
    mock_logger.info = MagicMock()
    mock_logger.error = MagicMock()

    with pytest.raises(ValueError, match="boom"):
        with log_execution(mock_logger, "failing_op", level="info", step="1"):
            raise ValueError("boom")

    # Start event should have been logged via info
    assert mock_logger.info.call_count == 1
    start_call = mock_logger.info.call_args_list[0]
    assert start_call[0][0] == "failing_op_start"

    # Failure should have been logged via error
    assert mock_logger.error.call_count == 1
    error_call = mock_logger.error.call_args_list[0]
    assert error_call[0][0] == "failing_op_failed"
    assert error_call[1]["status"] == "error"
    assert error_call[1]["error_type"] == "ValueError"
    assert error_call[1]["error_message"] == "boom"
    assert "elapsed_seconds" in error_call[1]


# ---------------------------------------------------------------------------
# Exception classes
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_validation_error_inherits_exception():
    """ValidationError must be a subclass of Exception."""
    err = ValidationError("bad input")
    assert isinstance(err, Exception)
    assert str(err) == "bad input"


@pytest.mark.unit
def test_numerical_error_inherits_exception():
    """NumericalError must be a subclass of Exception."""
    err = NumericalError("overflow")
    assert isinstance(err, Exception)
    assert str(err) == "overflow"


@pytest.mark.unit
def test_convergence_error_inherits_exception():
    """ConvergenceError must be a subclass of Exception."""
    err = ConvergenceError("did not converge after 1000 iterations")
    assert isinstance(err, Exception)
    assert str(err) == "did not converge after 1000 iterations"
