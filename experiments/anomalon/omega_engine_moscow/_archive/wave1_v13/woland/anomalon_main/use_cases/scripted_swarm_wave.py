"""Offline interval accounting with a caller-supplied scripted transport."""

from dataclasses import dataclass

from omega_engine_woland.domain.providers.scripted_wave_transport import ScriptedWaveTransport


@dataclass(frozen=True)
class WaveResult:
    peak_inflight: int
    message: str
    authority_effect: None = None


@dataclass(frozen=True)
class WaveRefusal:
    reason: str
    authority_effect: None = None


def peak_inflight(calls: tuple[tuple[int, int], ...]) -> int:
    """Count overlaps of half-open integer intervals, ending before starting at ties."""
    events = []
    for interval in calls:
        if len(interval) != 2:
            raise ValueError("each interval must have a start and end")
        start, end = interval
        if type(start) is not int or type(end) is not int or start >= end:
            raise ValueError("interval endpoints must be increasing integers")
        events.extend(((start, 1), (end, -1)))
    active = peak = 0
    for _, delta in sorted(events):
        active += delta
        peak = max(peak, active)
    return peak


def run_wave(
    calls: tuple[tuple[int, int], ...], transport: ScriptedWaveTransport | None
) -> WaveResult | WaveRefusal:
    """Dispatch one batch only through the provided port, or refuse without it."""
    if transport is None:
        return WaveRefusal("transport_required")
    batch = tuple(tuple(interval) for interval in calls)
    peak = peak_inflight(batch)
    message = transport(batch)
    if not isinstance(message, str):
        raise TypeError("scripted transport must return a string")
    return WaveResult(peak, message)
