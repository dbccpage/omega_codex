"""
--- yaml
title: hardware_monitor
file_name: hardware_monitor.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/system/hardware_monitor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Hardware utilization monitor -- The Sensor.

Returns current GPU and RAM utilization to inform the task router's
Tier 1.5 escalation decisions.  When local VRAM is under pressure
(GPU load > threshold or insufficient free RAM), the router offloads
large-context tasks to the Claude 3.5 Haiku API instead of burning
local resources.

Sprint 132 -- Agent 1: The Sensor.
"""

from __future__ import annotations

import logging
import subprocess
import sys
from dataclasses import dataclass

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class HardwareSnapshot:
    """Point-in-time hardware utilization reading.

    Attributes:
        gpu_load: GPU utilization as a fraction in [0.0, 1.0].
                  ``-1.0`` if GPU info is unavailable.
        gpu_memory_used_mb: GPU memory currently allocated (MiB).
        gpu_memory_total_mb: Total GPU memory (MiB).
        ram_used_mb: System RAM currently in use (MiB).
        ram_total_mb: Total system RAM (MiB).
        gpu_available: Whether a GPU was detected.
    """

    gpu_load: float
    gpu_memory_used_mb: float
    gpu_memory_total_mb: float
    ram_used_mb: float
    ram_total_mb: float
    gpu_available: bool

    @property
    def gpu_memory_load(self) -> float:
        """GPU VRAM utilization as a fraction in [0.0, 1.0]."""
        if self.gpu_memory_total_mb <= 0:
            return -1.0
        return self.gpu_memory_used_mb / self.gpu_memory_total_mb

    @property
    def ram_load(self) -> float:
        """System RAM utilization as a fraction in [0.0, 1.0]."""
        if self.ram_total_mb <= 0:
            return -1.0
        return self.ram_used_mb / self.ram_total_mb

    @property
    def under_pressure(self) -> bool:
        """Quick check: is the system under memory pressure?

        True when GPU load >= 0.8 or RAM load >= 0.9.
        """
        if self.gpu_available and self.gpu_load >= 0.8:
            return True
        if self.gpu_available and self.gpu_memory_load >= 0.85:
            return True
        return self.ram_load >= 0.9


# ---------------------------------------------------------------------------
# GPU sampling (nvidia-smi)
# ---------------------------------------------------------------------------


def _read_nvidia_smi() -> tuple[float, float, float] | None:
    """Query nvidia-smi for GPU utilization and memory.

    Returns:
        (gpu_load_fraction, memory_used_mb, memory_total_mb) or None.
    """
    try:
        result = subprocess.run(
            [
                "nvidia-smi",
                "--query-gpu=utilization.gpu,memory.used,memory.total",
                "--format=csv,noheader,nounits",
            ],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if result.returncode != 0:
            return None

        # Parse first GPU line: "45, 3201, 8192"
        line = result.stdout.strip().splitlines()[0]
        parts = [p.strip() for p in line.split(",")]
        gpu_pct = float(parts[0])
        mem_used = float(parts[1])
        mem_total = float(parts[2])
        return gpu_pct / 100.0, mem_used, mem_total

    except FileNotFoundError:
        logger.debug("nvidia-smi not found; no NVIDIA GPU detected")
        return None
    except (subprocess.TimeoutExpired, IndexError, ValueError) as exc:
        logger.debug("nvidia-smi parse error: %s", exc)
        return None


# ---------------------------------------------------------------------------
# RAM sampling (cross-platform)
# ---------------------------------------------------------------------------


def _read_ram() -> tuple[float, float]:
    """Return (used_mb, total_mb) for system RAM.

    Primary: psutil (works on Python 3.11 - 3.14+).
    Fallback: platform-specific commands if psutil is unavailable.
    """
    try:
        import psutil

        vm = psutil.virtual_memory()
        return vm.used / (1024 * 1024), vm.total / (1024 * 1024)
    except ImportError:
        logger.debug(
            "psutil not available (Python %s.%s). Falling back to OS commands.",
            sys.version_info.major,
            sys.version_info.minor,
        )
    except Exception as exc:
        logger.debug("psutil RAM read failed: %s. Falling back to OS commands.", exc)

    # Fallback: platform-specific without psutil
    if sys.platform == "win32":
        return _read_ram_windows()
    elif sys.platform == "darwin":
        return _read_ram_darwin()
    else:
        return _read_ram_linux()


def _read_ram_windows() -> tuple[float, float]:
    """Read RAM on Windows via PowerShell (preferred) or wmic (legacy).

    wmic is deprecated on modern Windows; PowerShell's Get-CimInstance is
    the recommended replacement.
    """
    # Try PowerShell first (works on all supported Windows versions)
    try:
        result = subprocess.run(
            [
                "powershell",
                "-NoProfile",
                "-Command",
                "(Get-CimInstance Win32_OperatingSystem | Select-Object TotalVisibleMemorySize, FreePhysicalMemory | ConvertTo-Json)",
            ],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if result.returncode == 0:
            import json

            data = json.loads(result.stdout.strip())
            total_kb = float(data["TotalVisibleMemorySize"])
            free_kb = float(data["FreePhysicalMemory"])
            total_mb = total_kb / 1024
            used_mb = (total_kb - free_kb) / 1024
            return used_mb, total_mb
    except Exception as exc:
        logger.debug("PowerShell RAM read failed: %s", exc)

    # Fallback to wmic (legacy, may not exist on newer Windows)
    try:
        total_result = subprocess.run(
            ["wmic", "OS", "get", "TotalVisibleMemorySize", "/value"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        free_result = subprocess.run(
            ["wmic", "OS", "get", "FreePhysicalMemory", "/value"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        total_kb = float(total_result.stdout.split("=")[1].strip())
        free_kb = float(free_result.stdout.split("=")[1].strip())
        total_mb = total_kb / 1024
        used_mb = (total_kb - free_kb) / 1024
        return used_mb, total_mb
    except Exception as exc:
        logger.debug("wmic RAM read failed: %s", exc)
        return 0.0, 0.0


def _read_ram_linux() -> tuple[float, float]:
    """Read RAM from /proc/meminfo on Linux."""
    try:
        with open("/proc/meminfo") as f:
            info: dict[str, int] = {}
            for line in f:
                parts = line.split()
                if len(parts) >= 2:
                    key = parts[0].rstrip(":")
                    info[key] = int(parts[1])  # kB
            total_kb = info.get("MemTotal", 0)
            available_kb = info.get("MemAvailable", info.get("MemFree", 0))
            total_mb = total_kb / 1024
            used_mb = (total_kb - available_kb) / 1024
            return used_mb, total_mb
    except Exception as exc:
        logger.debug("/proc/meminfo read failed: %s", exc)
        return 0.0, 0.0


def _read_ram_darwin() -> tuple[float, float]:
    """Read RAM on macOS via sysctl and vm_stat.

    Uses sysctl for total memory and vm_stat to parse memory usage statistics.
    """
    try:
        # Get total RAM in bytes using sysctl
        sysctl_result = subprocess.run(
            ["sysctl", "-n", "hw.memsize"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if sysctl_result.returncode != 0:
            raise RuntimeError("sysctl failed")

        total_bytes = int(sysctl_result.stdout.strip())
        total_mb = total_bytes / (1024 * 1024)

        # Get memory statistics using vm_stat
        vm_stat_result = subprocess.run(
            ["vm_stat"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if vm_stat_result.returncode != 0:
            raise RuntimeError("vm_stat failed")

        # Parse vm_stat output
        # Example lines: "Pages free:                               12345."
        lines = vm_stat_result.stdout.strip().splitlines()
        page_size = 4096  # Default macOS page size in bytes

        # Extract page size from first line if available
        if lines and "page size of" in lines[0]:
            page_size = int(lines[0].split()[-2])

        stats: dict[str, int] = {}
        for line in lines[1:]:
            if ":" in line:
                parts = line.split(":")
                key = parts[0].strip()
                value = parts[1].strip().rstrip(".")
                try:
                    stats[key] = int(value)
                except ValueError:
                    continue

        # Calculate used memory
        # Used = total - (free + inactive + speculative)
        free_pages = stats.get("Pages free", 0)
        inactive_pages = stats.get("Pages inactive", 0)
        speculative_pages = stats.get("Pages speculative", 0)

        available_pages = free_pages + inactive_pages + speculative_pages
        available_bytes = available_pages * page_size
        available_mb = available_bytes / (1024 * 1024)
        used_mb = total_mb - available_mb

        return used_mb, total_mb

    except FileNotFoundError:
        logger.debug("sysctl or vm_stat not found on macOS")
        return 0.0, 0.0
    except (subprocess.TimeoutExpired, ValueError, RuntimeError) as exc:
        logger.debug("macOS RAM read failed: %s", exc)
        return 0.0, 0.0


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def get_python_environment() -> dict[str, str]:
    """Return Python environment info for debugging VRAM collisions.

    Multiple Python installations can share the same GPU.  This function
    identifies which Python is running so that the task router can avoid
    scheduling overlapping GPU workloads across different environments.
    """
    return {
        "python_version": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
        "executable": sys.executable,
        "platform": sys.platform,
    }


def get_hardware_snapshot() -> HardwareSnapshot:
    """Capture a point-in-time snapshot of hardware utilization.

    This is a synchronous call (nvidia-smi subprocess ~50ms).
    For hot-path routing, consider caching the result for 1-2 seconds.
    """
    gpu_info = _read_nvidia_smi()
    ram_used, ram_total = _read_ram()

    if gpu_info is not None:
        gpu_load, gpu_mem_used, gpu_mem_total = gpu_info
        return HardwareSnapshot(
            gpu_load=gpu_load,
            gpu_memory_used_mb=gpu_mem_used,
            gpu_memory_total_mb=gpu_mem_total,
            ram_used_mb=ram_used,
            ram_total_mb=ram_total,
            gpu_available=True,
        )

    return HardwareSnapshot(
        gpu_load=-1.0,
        gpu_memory_used_mb=0.0,
        gpu_memory_total_mb=0.0,
        ram_used_mb=ram_used,
        ram_total_mb=ram_total,
        gpu_available=False,
    )
