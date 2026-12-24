"""Pinned source and receipt helpers for phase count."""
import re
from custody import guide_bytes as source_bytes


def source_path(module):
    return "lean4/" + module.replace(".", "/") + ".lean"


def imports(raw):
    return re.findall(r"^import ([\w.]+)\s*$", raw.decode("utf8"), re.M)
