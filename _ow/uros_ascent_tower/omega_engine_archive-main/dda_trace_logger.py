from __future__ import annotations

import json
import hashlib
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional

from omega_discrete_deformation_algebra.types import DdaLetter


def _get_default_trace_dir() -> Path:
    repo_root = Path(__file__).resolve().parents[2]
    trace_dir = repo_root / ".agents" / "dda_traces"
    trace_dir.mkdir(parents=True, exist_ok=True)
    return trace_dir


def _step_hash(record: Dict[str, Any]) -> str:
    payload = {k: v for k, v in record.items() if k != "step_hash"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), default=str)
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


class TraceLogger:

    def __init__(
        self,
        runner_id: str,
        campaign_name: str = "",
        trace_dir: Optional[Path] = None,
    ) -> None:
        self.runner_id = runner_id
        self.campaign_name = campaign_name or runner_id
        self.trace_dir = Path(trace_dir) if trace_dir else _get_default_trace_dir()
        self.trace_dir.mkdir(parents=True, exist_ok=True)
        self.run_id = uuid.uuid4().hex[:12]
        self.jsonl_path = self.trace_dir / f"{self.runner_id}_{self.run_id}_dda_trace.jsonl"
        self._last_hash: Optional[str] = None
        self._step_counter = 0
        self.steps: List[Dict[str, Any]] = []

    def __enter__(self) -> TraceLogger:
        self.record_step(
            letter=DdaLetter.C,
            action_name=f"start:{self.runner_id}",
            input_state=f"INITIAL_EXPOSURE:{self.runner_id}",
            output_state=f"RUNNING:{self.runner_id}",
            witness=f"WIT_START_{self.run_id}",
        )
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> None:
        if exc_type is not None:
            self.record_step(
                letter=DdaLetter.M,
                action_name=f"fail:{self.runner_id}",
                input_state=f"RUNNING:{self.runner_id}",
                output_state=f"FAILED:{self.runner_id}",
                witness=f"WIT_FAIL_{self.run_id}",
                refusal_reason=str(exc_val) or exc_type.__name__,
            )
        else:
            self.record_step(
                letter=DdaLetter.I,
                action_name=f"integrate:{self.runner_id}",
                input_state=f"RUNNING:{self.runner_id}",
                output_state=f"COMPLETED:{self.runner_id}",
                witness=f"WIT_INTEGRATE_{self.run_id}",
            )
        self.record_step(
            letter=DdaLetter.T,
            action_name=f"terminalize:{self.runner_id}",
            input_state=f"COMPLETED:{self.runner_id}",
            output_state=f"TERMINALIZED:{self.runner_id}",
            witness=f"WIT_TERMINAL_{self.run_id}",
        )

    def record_step(
        self,
        letter: DdaLetter | str,
        action_name: str,
        input_state: str,
        output_state: str,
        witness: str,
        residual_energy: float = 0.0,
        refusal_reason: Optional[str] = None,
        cochain_dim: str = "C1",
        coboundary_map: str = "d1",
    ) -> Dict[str, Any]:
        self._step_counter += 1
        letter_str = letter.value if isinstance(letter, DdaLetter) else str(letter)

        record: Dict[str, Any] = {
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "runner_id": self.runner_id,
            "campaign": self.campaign_name,
            "run_id": self.run_id,
            "step_id": f"DDA_STEP_{self._step_counter:03d}",
            "letter": letter_str,
            "action_name": action_name,
            "cochain_dim": cochain_dim,
            "coboundary_map": coboundary_map,
            "input_state": input_state,
            "output_state": output_state,
            "witness": witness,
            "residual_energy": residual_energy,
            "refusal_reason": refusal_reason,
            "authority_effect": "None",
            "prev_step_hash": self._last_hash,
        }
        record["step_hash"] = _step_hash(record)
        self._last_hash = record["step_hash"]

        self.steps.append(record)

        with open(self.jsonl_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(record) + "\n")

        return record
