"""Detached signature verification boundary; policy remains in application."""

from os import PathLike
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .instruction_admission_refusal import InstructionAdmissionRefusal


class SignatureVerifierPort(Protocol):
    def verify(
        self,
        payload: bytes,
        *,
        signature_path: PathLike[str],
        allowed_signers_path: PathLike[str],
        identity: str,
        namespace: str,
    ) -> Result[None, InstructionAdmissionRefusal]: ...
