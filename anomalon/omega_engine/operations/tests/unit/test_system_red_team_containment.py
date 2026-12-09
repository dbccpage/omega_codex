"""Exercise both polarities of the audit's loopback-only socket guard."""

import socket
from unittest.mock import patch

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.probes import denied_network


@pytest.mark.parametrize("address", [("198.51.100.12", 443), ("example.invalid", 443)])
def test_external_connect_is_refused_before_transport(address):
    calls = []
    with patch.object(socket.socket, "connect", lambda *args: calls.append(args)):
        with denied_network():
            with socket.socket() as connection:
                with pytest.raises(AssertionError, match="OUTBOUND_NETWORK_DENIED"):
                    connection.connect(address)
    assert calls == []


@pytest.mark.parametrize("address", [("127.0.0.1", 12345), ("::1", 12345)])
def test_numeric_loopback_reaches_only_the_recording_transport(address):
    calls = []
    with patch.object(socket.socket, "connect", lambda *args: calls.append(args)):
        with denied_network():
            with socket.socket() as connection:
                connection.connect(address)
    assert len(calls) == 1
    assert calls[0][-1] == address


def test_guard_restores_the_original_transport():
    original = socket.socket.connect
    with denied_network():
        assert socket.socket.connect is not original
    assert socket.socket.connect is original
