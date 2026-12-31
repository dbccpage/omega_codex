"""Resource measurement (implements the ``ResourceMeter`` port).

Elapsed wall time, CPU time, Python-heap peak (``tracemalloc``) and process peak RSS
(``resource.getrusage`` on POSIX, ``GetProcessMemoryInfo`` on Windows). The heap
trace slows the run, so it is off unless asked for (``--trace-heap``).
"""
from __future__ import annotations

import os
import platform
import sys
import time
import tracemalloc

from lean_estate.domain.values import UNKNOWN


def _windows_peak_mb():
    try:
        import ctypes
        from ctypes import wintypes

        class Counters(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD),
                        ("PeakWorkingSetSize", ctypes.c_size_t), ("WorkingSetSize", ctypes.c_size_t),
                        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t), ("QuotaPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t), ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                        ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]

        counters = Counters()
        counters.cb = ctypes.sizeof(Counters)
        handle = ctypes.windll.kernel32.GetCurrentProcess()
        if not ctypes.windll.psapi.GetProcessMemoryInfo(handle, ctypes.byref(counters), counters.cb):
            return UNKNOWN
        return round(counters.PeakWorkingSetSize / (1024 * 1024), 1)
    except (AttributeError, OSError, ImportError):
        return UNKNOWN


def _peak_rss_mb():
    try:
        import resource
    except ImportError:
        return _windows_peak_mb()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    scale = 1 if sys.platform == "darwin" else 1024
    return round(peak * scale / (1024 * 1024), 1)


class ProcessResourceMeter:
    def __init__(self, trace_heap: bool = False):
        self.trace_heap = trace_heap

    def start(self) -> None:
        self._t0 = time.perf_counter()
        self._c0 = time.process_time()
        if self.trace_heap:
            tracemalloc.start()

    def stop(self) -> dict:
        heap_peak = UNKNOWN
        if self.trace_heap and tracemalloc.is_tracing():
            _current, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            heap_peak = round(peak / (1024 * 1024), 1)
        return {
            "elapsed_seconds": round(time.perf_counter() - self._t0, 2),
            "cpu_seconds": round(time.process_time() - self._c0, 2),
            "python_heap_peak_mb": heap_peak,
            "process_peak_rss_mb": _peak_rss_mb(),
            "python": platform.python_version(),
            "platform": platform.platform(),
            "cpu_count": os.cpu_count(),
        }
