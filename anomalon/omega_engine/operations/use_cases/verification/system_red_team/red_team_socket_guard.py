"""Loopback-only test transport guard, importable without the subject package.

This is containment for reviewed Python fixtures, not an arbitrary-code sandbox.
It does not intercept child processes or native networking. AuthorityEffect: None.
"""

import ipaddress
import socket
from contextlib import ExitStack, contextmanager
from unittest.mock import patch


def allowed(address):
    try:
        return isinstance(address, tuple) and ipaddress.ip_address(address[0]).is_loopback
    except (ValueError, TypeError, IndexError):
        return False


@contextmanager
def denied_network():
    def guarded(original, address_position):
        def invoke(*args, **kwargs):
            address = kwargs.get("address")
            if address is None and args:
                address = args[address_position]
            if not allowed(address):
                raise AssertionError("RED_TEAM_OUTBOUND_NETWORK_DENIED")
            return original(*args, **kwargs)
        return invoke

    with ExitStack() as stack:
        for name in ("connect", "connect_ex", "sendto"):
            original = getattr(socket.socket, name)
            stack.enter_context(patch.object(socket.socket, name, guarded(original, -1)))
        stack.enter_context(patch.object(socket, "create_connection",
                                        guarded(socket.create_connection, 0)))
        yield


def pytest_configure(config):
    """Opt-in plugin; applies in the controller and every xdist worker."""
    guard = denied_network()
    guard.__enter__()
    config.add_cleanup(lambda: guard.__exit__(None, None, None))
