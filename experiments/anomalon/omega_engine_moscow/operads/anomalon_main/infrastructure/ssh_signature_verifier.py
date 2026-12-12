"""OpenSSH verification adapter with a bounded process invocation."""

import shutil
import subprocess
from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.instruction_admission_refusal import InstructionAdmissionRefusal


class SshSignatureVerifier:
    def __init__(self, executable: str | None = None) -> None:
        self.executable = executable

    def verify(
        self,
        payload: bytes,
        *,
        signature_path: Path,
        allowed_signers_path: Path,
        identity: str,
        namespace: str,
    ) -> Result[None, InstructionAdmissionRefusal]:
        try:
            present = (
                signature_path.is_file()
                and signature_path.stat().st_size <= 8192
                and allowed_signers_path.is_file()
            )
        except OSError:
            present = False
        if not present:
            return Err(InstructionAdmissionRefusal("SIGNATURE_OR_TRUST_ROOT_MISSING"))
        executable = self.executable or shutil.which("ssh-keygen")
        if not executable:
            return Err(InstructionAdmissionRefusal("SIGNATURE_VERIFIER_UNAVAILABLE"))
        try:
            result = subprocess.run(
                [
                    executable,
                    "-Y",
                    "verify",
                    "-f",
                    str(allowed_signers_path),
                    "-I",
                    identity,
                    "-n",
                    namespace,
                    "-s",
                    str(signature_path),
                ],
                input=payload,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                timeout=5,
                check=False,
                close_fds=True,
            )
        except (OSError, subprocess.TimeoutExpired):
            return Err(InstructionAdmissionRefusal("SIGNATURE_VERIFIER_FAILED"))
        if result.returncode != 0:
            return Err(InstructionAdmissionRefusal("SIGNATURE_INVALID"))
        return Ok(None)
