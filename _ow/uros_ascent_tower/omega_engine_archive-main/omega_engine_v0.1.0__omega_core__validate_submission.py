#!/usr/bin/env python3
"""Validate a submission.zip for the NVIDIA Nemotron Model Reasoning Challenge.

Checks:
1. submission.zip can be unzipped
2. adapter_config.json exists and is valid JSON
3. LoRA rank (r) <= 32
4. base_model references Nemotron-3-Nano-30B
5. At least one .safetensors file present

Usage:
    python validate_submission.py submission.zip
    python validate_submission.py path/to/submission.zip
"""

import json
import sys
import zipfile
from pathlib import Path

MODEL_NAME = "nvidia/Nemotron-3-Nano-30B"
MAX_RANK = 32


def validate(zip_path: str) -> bool:
    """Validate a submission zip file. Returns True if valid."""
    errors = []
    warnings = []

    # Check file exists
    if not Path(zip_path).exists():
        print(f"FAIL: File not found: {zip_path}")
        return False

    # Check it's a valid zip
    if not zipfile.is_zipfile(zip_path):
        print(f"FAIL: Not a valid zip file: {zip_path}")
        return False

    with zipfile.ZipFile(zip_path, "r") as zf:
        names = zf.namelist()
        print(f"Contents: {names}")

        # Check adapter_config.json
        config_candidates = [n for n in names if n.endswith("adapter_config.json")]
        if not config_candidates:
            errors.append("adapter_config.json not found in zip")
        else:
            config_name = config_candidates[0]
            try:
                config_data = json.loads(zf.read(config_name))
            except json.JSONDecodeError as e:
                errors.append(f"adapter_config.json is not valid JSON: {e}")
                config_data = None

            if config_data is not None:
                # Check LoRA rank
                rank = config_data.get("r")
                if rank is None:
                    errors.append("adapter_config.json missing 'r' (LoRA rank) field")
                elif rank > MAX_RANK:
                    errors.append(f"LoRA rank r={rank} exceeds maximum allowed ({MAX_RANK})")
                else:
                    print(f"  LoRA rank: r={rank} (max {MAX_RANK}) -- OK")

                # Check alpha
                alpha = config_data.get("lora_alpha")
                if alpha is not None:
                    print(f"  LoRA alpha: {alpha}")

                # Check base model
                base_model = config_data.get("base_model_name_or_path", "")
                if MODEL_NAME not in base_model:
                    errors.append(
                        f"base_model_name_or_path = '{base_model}' "
                        f"does not reference {MODEL_NAME}"
                    )
                else:
                    print(f"  Base model: {base_model} -- OK")

                # Check target modules
                targets = config_data.get("target_modules", [])
                print(f"  Target modules: {targets}")

                # Check peft_type
                peft_type = config_data.get("peft_type", "")
                if peft_type != "LORA":
                    warnings.append(f"peft_type = '{peft_type}' (expected 'LORA')")
                else:
                    print(f"  PEFT type: {peft_type} -- OK")

        # Check safetensors
        safetensors_files = [n for n in names if n.endswith(".safetensors")]
        if not safetensors_files:
            errors.append("No .safetensors file found in zip")
        else:
            for sf in safetensors_files:
                info = zf.getinfo(sf)
                print(f"  Safetensors: {sf} ({info.file_size} bytes) -- OK")

    # Report
    if warnings:
        for w in warnings:
            print(f"WARNING: {w}")

    if errors:
        for e in errors:
            print(f"FAIL: {e}")
        print("\nResult: FAIL")
        return False

    print("\nResult: PASS")
    return True


def main():
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} <submission.zip>")
        sys.exit(1)

    zip_path = sys.argv[1]
    success = validate(zip_path)
    sys.exit(0 if success else 1)


if __name__ == "__main__":
    main()
