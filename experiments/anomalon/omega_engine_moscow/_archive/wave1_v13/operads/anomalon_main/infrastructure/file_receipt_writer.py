"""Resolve receipt destinations and enforce the application corpus-write policy."""

import os
from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.receipt_write_error import ReceiptWriteError
from ..application.governance_digest.receipt_path import (
    receipt_destination_allowed as destination_policy,
)


def receipt_destination_allowed(path: str, root: Path | None = None) -> bool:
    base = (root or Path.cwd()).resolve()
    candidate = Path(path)
    if not candidate.is_absolute():
        candidate = base / candidate
    return destination_policy(str(candidate), base, candidate.resolve())


def write_receipt(
    path: str, payload: str, root: Path | None = None
) -> Result[None, ReceiptWriteError]:
    return FileReceiptWriter().write(path, payload, root or Path.cwd())


class FileReceiptWriter:
    def write(self, path: str, payload: str, root: Path) -> Result[None, ReceiptWriteError]:
        try:
            base = root.resolve()
            if not receipt_destination_allowed(path, base):
                return Err(
                    ReceiptWriteError(
                        "RECEIPT_DESTINATION_REFUSED", f"receipt destination is not allowed: {path}"
                    )
                )
            destination = Path(path)
            if not destination.is_absolute():
                destination = base / destination
            lexical = Path(os.path.normpath(destination))
            base_lexical = Path(os.path.normpath(base))
            try:
                relative = lexical.relative_to(base_lexical)
            except ValueError:
                relative = None
            if relative is not None:
                cursor = base_lexical
                for part in relative.parts:
                    cursor = cursor / part
                    if cursor.is_symlink():
                        return Err(
                            ReceiptWriteError(
                                "RECEIPT_DESTINATION_REFUSED",
                                f"receipt destination follows a symlink: {path}",
                            )
                        )
                resolved = destination.resolve()
                try:
                    resolved.relative_to(base)
                except ValueError:
                    return Err(
                        ReceiptWriteError(
                            "RECEIPT_DESTINATION_REFUSED",
                            f"receipt destination escapes the workspace: {path}",
                        )
                    )
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(payload, encoding="utf-8", newline="\n")
            return Ok(None)
        except (OSError, UnicodeError, ValueError) as exc:
            return Err(ReceiptWriteError("RECEIPT_WRITE_FAILED", str(exc)))
