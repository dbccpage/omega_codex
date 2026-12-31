"""Every test here runs the engine built from this checkout, unless SG_ENGINE names another."""
import json
import os
import subprocess
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parents[1]


def pytest_configure(config):
    if "SG_ENGINE" in os.environ:
        return
    built = subprocess.run(["cargo", "build", "--locked", "--quiet", "--message-format=json-render-diagnostics"],
                           cwd=CODE, stdout=subprocess.PIPE, text=True)
    if built.returncode:
        raise pytest.UsageError("the engine does not build, so there is nothing to test")
    made = [json.loads(line) for line in built.stdout.splitlines()]
    [engine] = [m["executable"] for m in made if m.get("executable") and m["target"]["name"] == "sg"]
    os.environ["SG_ENGINE"] = engine


def pytest_report_header(config):
    return f"engine: {os.environ['SG_ENGINE']}"
