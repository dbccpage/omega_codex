"""Resolve the historical experiments.u0 package name to the archived studies."""

from pathlib import Path

__path__.append(str(Path(__file__).resolve().parents[2] / "atlas/archive/000_genesis/000_u0_eschaton"))
