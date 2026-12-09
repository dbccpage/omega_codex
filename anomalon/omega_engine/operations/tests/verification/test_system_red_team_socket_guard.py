# -*- coding: utf-8 -*-
"""Tests for system red team loopback transport guard.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/verification/)
AuthorityEffect: None.
"""

from __future__ import annotations

import socket
from unittest.mock import MagicMock, patch

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.red_team_socket_guard import (
    allowed,
    denied_network,
    pytest_configure,
)


@pytest.mark.parametrize(
    "address",
    [
        ("127.0.0.1", 80),
        ("127.0.0.2", 8080),
        ("127.255.255.254", 443),
        ("::1", 80),
        ("0:0:0:0:0:0:0:1", 9000),
    ],
)
def test_allowed_returns_true_for_valid_loopback(address: tuple[str, int]) -> None:
    """Valid IPv4 and IPv6 loopback tuples evaluate to True."""
    assert allowed(address) is True


@pytest.mark.parametrize(
    "address",
    [
        ("8.8.8.8", 53),
        ("93.184.216.34", 80),
        ("192.168.1.1", 8080),
        ("10.0.0.1", 443),
        ("172.16.0.1", 22),
        ("2001:db8::1", 80),
        ("fe80::1", 80),
        ("localhost", 80),
        ("example.com", 443),
        ("invalid-ip", 1234),
    ],
)
def test_allowed_returns_false_for_non_loopback_or_hostname(address: tuple[str, int]) -> None:
    """Public IPs, private non-loopback IPs, and unresolvable hostnames evaluate to False."""
    assert allowed(address) is False


@pytest.mark.parametrize(
    "malformed",
    [
        None,
        "127.0.0.1",
        127001,
        ["127.0.0.1", 80],
        {"address": "127.0.0.1"},
        (),
        (None, 80),
        (127001, 80),
        (object(), 80),
    ],
)
def test_allowed_handles_malformed_inputs_without_exception(malformed: object) -> None:
    """Malformed or unexpected input types return False without raising exceptions."""
    assert allowed(malformed) is False


@pytest.mark.parametrize("method_name", ["connect", "connect_ex", "sendto"])
def test_denied_network_blocks_socket_external_calls(method_name: str) -> None:
    """Socket methods attempting external connection trigger RED_TEAM_OUTBOUND_NETWORK_DENIED."""
    with denied_network():
        sock = socket.socket()
        try:
            method = getattr(sock, method_name)
            with pytest.raises(AssertionError, match="RED_TEAM_OUTBOUND_NETWORK_DENIED"):
                method(("93.184.216.34", 80))
        finally:
            sock.close()


def test_denied_network_blocks_create_connection() -> None:
    """socket.create_connection to non-loopback addresses triggers RED_TEAM_OUTBOUND_NETWORK_DENIED."""
    with denied_network():
        with pytest.raises(AssertionError, match="RED_TEAM_OUTBOUND_NETWORK_DENIED"):
            socket.create_connection(("93.184.216.34", 80))


def test_denied_network_blocks_keyword_address_argument() -> None:
    """Supplying address via kwargs is intercepted and blocked."""
    with denied_network():
        sock = socket.socket()
        try:
            with pytest.raises(AssertionError, match="RED_TEAM_OUTBOUND_NETWORK_DENIED"):
                sock.connect(address=("8.8.8.8", 53))
        finally:
            sock.close()


@pytest.mark.parametrize("loopback_addr", [("127.0.0.1", 9999), ("::1", 9999)])
def test_denied_network_allows_loopback_socket_calls(loopback_addr: tuple[str, int]) -> None:
    """Loopback addresses pass through to the underlying socket transport."""
    mock_connect = MagicMock(return_value=0)
    with patch.object(socket.socket, "connect", mock_connect):
        with denied_network():
            sock = socket.socket()
            try:
                sock.connect(loopback_addr)
            finally:
                sock.close()
    mock_connect.assert_called_once()
    assert mock_connect.call_args[0][-1] == loopback_addr


def test_denied_network_allows_loopback_create_connection() -> None:
    """socket.create_connection to loopback passes through without assertion error."""
    mock_create = MagicMock(return_value=MagicMock())
    with patch.object(socket, "create_connection", mock_create):
        with denied_network():
            conn = socket.create_connection(("127.0.0.1", 8080))
            assert conn is not None
    mock_create.assert_called_once_with(("127.0.0.1", 8080))


def test_denied_network_restores_original_functions_on_exit() -> None:
    """Exiting the context manager cleans up all patches cleanly."""
    orig_connect = socket.socket.connect
    orig_connect_ex = socket.socket.connect_ex
    orig_sendto = socket.socket.sendto
    orig_create_conn = socket.create_connection

    with denied_network():
        assert socket.socket.connect is not orig_connect
        assert socket.socket.connect_ex is not orig_connect_ex
        assert socket.socket.sendto is not orig_sendto
        assert socket.create_connection is not orig_create_conn

    assert socket.socket.connect is orig_connect
    assert socket.socket.connect_ex is orig_connect_ex
    assert socket.socket.sendto is orig_sendto
    assert socket.create_connection is orig_create_conn


def test_pytest_configure_registers_cleanup() -> None:
    """pytest_configure activates the guard and registers a cleanup callable."""
    mock_config = MagicMock()
    cleanups = []
    mock_config.add_cleanup.side_effect = lambda cb: cleanups.append(cb)

    orig_connect = socket.socket.connect
    pytest_configure(mock_config)

    try:
        mock_config.add_cleanup.assert_called_once()
        assert socket.socket.connect is not orig_connect
        # Calling cleanup restores unpatched functions
        cleanups[0]()
        assert socket.socket.connect is orig_connect
    finally:
        # Guarantee restoration in case of assertion failure
        if socket.socket.connect is not orig_connect and cleanups:
            cleanups[0]()
