from __future__ import annotations

"Regulatory T-Cell (Treg) Supervisor for Operad Compositions.\n\nMonitors anti-skill operations during planar substitution and operadic evaluation.\nIf an operation's independently checked false-suppression rate\nexceeds the tolerance threshold tau (default 2/5 = 40%) once at least\n``min_suppressions`` suppressions have been observed (default 3), the supervisor\nsynthesizes a RegulatoryAntibody record and downgrades the operation to\nDIAGNOSTIC_ONLY. The sample floor prevents a single checked false positive\nfrom downgrading a learned blocking gate. Missing evidence never counts.\n\nAuthorityEffect: None.\n"
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import re
from .checked_false_positive import CheckedFalsePositive
from .operad_treg_receipt import OperadTregReceipt
from .operad_treg_supervisor import OperadTregSupervisor
from .treg_support import _EXPORTS as __all__
