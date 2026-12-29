from __future__ import annotations

import argparse
import datetime
import io
import json
import re
import sys
import tokenize
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional
from .hunt_antipatterns_support import (
    FROZEN_OR_IGNORED_DIRS,
    find_repo_root,
    main,
    run_hunter,
    scan_file,
)
from .pattern_finding import PatternFinding


@dataclass
class ScanReceipt:
    scan_id: str
    timestamp_utc: str
    authority_effect: str
    scanned_files_count: int
    findings: List[PatternFinding] = field(default_factory=list)
    healthy_certifications: List[Dict[str, Any]] = field(default_factory=list)
    status: str = "PASS"
