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


@dataclass
class PatternFinding:
    pattern_id: str
    pattern_name: str
    category: str
    language: str
    file_path: str
    line_number: int
    matched_snippet: str
    dual_pattern: str
    remediation_advice: str
