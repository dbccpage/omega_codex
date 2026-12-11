from __future__ import annotations

import argparse
import difflib
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from .auto_learn_support import (
    apply_high_confidence_fix,
    discover_suggestions_for_files,
    discover_suggestions_from_repo,
    execute_auto_learn_repair,
    extract_mypy_error_codes,
    extract_remediation_suggestions,
    find_repo_root,
    main,
    repair_ap_md_058,
    repair_ap_py_001,
    repair_file,
)
from .file_repair_receipt import FileRepairReceipt


@dataclass
class AutoLearnRepairReport:
    authority_effect: str = "None"
    total_suggestions: int = 0
    repaired_files_count: int = 0
    total_corrections_applied: int = 0
    total_corrections_skipped: int = 0
    files: List[FileRepairReceipt] = field(default_factory=list)
    overall_status: str = "PASS"
