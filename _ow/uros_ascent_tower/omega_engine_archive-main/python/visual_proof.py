"""
--- yaml
title: visual_proof
file_name: visual_proof.py
file_location: ~/anomalon/anomalon_kernel/application/services/visual_proof.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Visual Proof Engine -- matplotlib-based plotting for blog post visual proofs.

STORY-122-001: Sprint 122.
"""

from __future__ import annotations

import logging
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)

DANGEROUS_IMPORTS = frozenset(
    {
        "os",
        "subprocess",
        "shutil",
        "sys",
        "importlib",
        "ctypes",
        "socket",
        "http",
        "urllib",
        "requests",
        "pathlib",
        "glob",
        "signal",
        "multiprocessing",
        "threading",
        "pickle",
        "shelve",
        "marshal",
    }
)

ACADEMIC_STYLE_PREAMBLE = """
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

# Academic styling
plt.rcParams.update({
    'font.family': 'serif',
    'font.size': 11,
    'axes.labelsize': 13,
    'axes.titlesize': 14,
    'xtick.labelsize': 10,
    'ytick.labelsize': 10,
    'legend.fontsize': 10,
    'figure.figsize': (8, 6),
    'figure.dpi': 300,
    'axes.grid': True,
    'grid.alpha': 0.3,
    'axes.spines.top': False,
    'axes.spines.right': False,
})
"""

SUBPROCESS_TIMEOUT = 30


@dataclass(frozen=True)
class VLMCheck:
    """Result from VLM (Vision Language Model) verification of rendered plot."""

    readable: bool
    issues: list[str]


class VisualProofEngine(Engine):
    """Matplotlib-based plotting engine for academic-style visual proofs.

    Generates 300 DPI PNGs from matplotlib code strings. Code is:
    1. Checked for dangerous imports
    2. Optionally hardened via DiamondPressEngine (via registry)
    3. Prefixed with academic styling and matplotlib.use('Agg')
    4. Executed in a subprocess with 30s timeout
    5. Optionally verified via Claude Vision API (VLM)

    STORY-122-001: Sprint 122.
    """

    name = "visual_proof"

    def __init__(self, vlm_client: Any | None = None, **kwargs: Any) -> None:
        super().__init__(**kwargs)
        self._vlm_client = vlm_client  # Anthropic client for VLM verification

    def _check_dangerous_imports(self, code: str) -> list[str]:
        """Check for dangerous import statements in code."""
        found = []
        # Match 'import X', 'from X import', 'import X as Y', etc.
        import_pattern = re.compile(r"(?:^|\n)\s*(?:import|from)\s+([a-zA-Z_][a-zA-Z0-9_.]*)")
        for match in import_pattern.finditer(code):
            module = match.group(1).split(".")[0]
            if module in DANGEROUS_IMPORTS:
                found.append(module)
        return found

    def _inject_preamble(self, code: str) -> str:
        """Inject academic styling preamble and ensure Agg backend."""
        # Remove any existing matplotlib.use() calls
        code = re.sub(r"matplotlib\.use\(['\"][^'\"]+['\"]\)", "", code)
        # Remove any existing 'import matplotlib' or 'matplotlib.use' lines that we'll replace
        lines = code.split("\n")
        filtered = []
        for line in lines:
            stripped = line.strip()
            if stripped.startswith("import matplotlib") and "pyplot" not in stripped:
                continue
            if "matplotlib.use(" in stripped:
                continue
            filtered.append(line)

        return ACADEMIC_STYLE_PREAMBLE + "\n" + "\n".join(filtered)

    def _build_execution_script(self, code: str, output_path: str, dpi: int) -> str:
        """Build complete script with save command."""
        save_code = f"""
# Save figure
plt.savefig(r'{output_path}', dpi={dpi}, bbox_inches='tight', facecolor='white', edgecolor='none')
plt.close('all')
print('SUCCESS')
"""
        return code + "\n" + save_code

    def _execute_in_subprocess(self, script: str, timeout: int = SUBPROCESS_TIMEOUT) -> tuple[bool, str]:
        """Execute matplotlib code in isolated subprocess."""
        with tempfile.NamedTemporaryFile(mode="w", suffix=".py", delete=False, encoding="utf-8") as f:
            f.write(script)
            script_path = f.name

        try:
            result = subprocess.run(
                [sys.executable, script_path],
                capture_output=True,
                text=True,
                timeout=timeout,
                cwd=tempfile.gettempdir(),
                check=False,
            )

            if result.returncode == 0 and "SUCCESS" in result.stdout:
                return True, result.stdout
            else:
                error = result.stderr or result.stdout or "Unknown error"
                return False, error
        except subprocess.TimeoutExpired:
            return False, f"Subprocess timed out after {timeout}s"
        except Exception as e:
            return False, str(e)
        finally:
            try:
                Path(script_path).unlink(missing_ok=True)
            except OSError:
                pass

    async def _vlm_verify(self, image_path: str) -> VLMCheck:
        """Verify rendered image readability via Claude Vision API."""
        if self._vlm_client is None:
            return VLMCheck(readable=True, issues=["VLM client not configured; skipping verification"])

        try:
            import base64

            image_data = Path(image_path).read_bytes()
            b64_image = base64.b64encode(image_data).decode("utf-8")

            message = self._vlm_client.messages.create(
                model="claude-sonnet-4-20250514",
                max_tokens=1024,
                messages=[
                    {
                        "role": "user",
                        "content": [
                            {
                                "type": "image",
                                "source": {
                                    "type": "base64",
                                    "media_type": "image/png",
                                    "data": b64_image,
                                },
                            },
                            {
                                "type": "text",
                                "text": (
                                    "Analyze this scientific/mathematical plot for readability issues. "
                                    "Check for: overlapping labels, illegible fonts, incorrect axis labels, "
                                    "missing legends where needed, cluttered layout. "
                                    'Respond with JSON: {"readable": true/false, "issues": ["issue1", ...]}'
                                ),
                            },
                        ],
                    }
                ],
            )

            import json

            response_text = message.content[0].text
            # Try to parse JSON from response
            try:
                data = json.loads(response_text)
            except json.JSONDecodeError:
                # Try to find JSON in response
                json_match = re.search(r"\{[^}]+\}", response_text, re.DOTALL)
                if json_match:
                    data = json.loads(json_match.group())
                else:
                    return VLMCheck(readable=True, issues=["Could not parse VLM response"])

            return VLMCheck(
                readable=bool(data.get("readable", True)),
                issues=list(data.get("issues", [])),
            )
        except Exception as e:
            logger.warning("VLM verification failed: %s", e)
            return VLMCheck(readable=True, issues=[f"VLM verification error: {e}"])

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process matplotlib code into a rendered PNG.

        input.content must be a dict with:
        - code (str): matplotlib code string
        - output_path (str): path to save PNG
        - dpi (int, optional): DPI for output (default 300)

        input.context may contain:
        - vlm_verify (bool): whether to run VLM verification (default False)
        - harden (bool): whether to run Diamond Press hardening (default True)
        """
        request_id = input.request_id

        try:
            content = input.content
            if not isinstance(content, dict):
                return EngineOutput.failure(request_id, "content must be a dict with 'code' and 'output_path'")

            code = content.get("code", "")
            output_path = content.get("output_path", "")
            dpi = content.get("dpi", 300)

            if not code:
                return EngineOutput.failure(request_id, "empty code")
            if not output_path:
                return EngineOutput.failure(request_id, "empty output_path")

            context = input.context or {}
            vlm_verify = context.get("vlm_verify", False)
            harden = context.get("harden", True)

            # 1. Check for dangerous imports
            dangerous = self._check_dangerous_imports(code)
            if dangerous:
                return EngineOutput.failure(request_id, f"Dangerous imports detected: {', '.join(dangerous)}")

            # 2. Optionally harden via Diamond Press
            if harden and self._registry is not None:
                diamond = self._registry.get("diamond_press")
                if diamond is not None:
                    harden_input = EngineInput.create(
                        content={"task": f"Harden this matplotlib code:\n{code}"},
                        context={"source": "visual_proof"},
                    )
                    harden_result = await diamond.process(harden_input)
                    if harden_result.success and harden_result.result:
                        hardened_code = getattr(harden_result.result, "code", None)
                        if hardened_code:
                            code = hardened_code
                    logger.info("Diamond Press hardening applied")

            # 3. Inject preamble (matplotlib.use('Agg') + academic styling)
            styled_code = self._inject_preamble(code)

            # 4. Build execution script with save command
            script = self._build_execution_script(styled_code, output_path, dpi)

            # Verify matplotlib.use('Agg') is in the script
            if "matplotlib.use('Agg')" not in script:
                return EngineOutput.failure(request_id, "Failed to inject Agg backend")

            # 5. Execute in subprocess
            success, output = self._execute_in_subprocess(script)

            if not success:
                return EngineOutput.failure(request_id, f"Matplotlib execution failed: {output}")

            # Verify output file exists
            output_file = Path(output_path)
            if not output_file.exists():
                return EngineOutput.failure(request_id, "Output image file was not created")

            # 6. Get image dimensions
            file_size = output_file.stat().st_size

            result: dict[str, Any] = {
                "image_path": str(output_path),
                "format": "png",
                "dpi": dpi,
                "file_size": file_size,
            }

            # 7. Optional VLM verification
            if vlm_verify:
                vlm_result = await self._vlm_verify(str(output_path))
                result["vlm_check"] = {
                    "readable": vlm_result.readable,
                    "issues": vlm_result.issues,
                }

            return EngineOutput(
                request_id=request_id,
                result=result,
                success=True,
                metadata={"engine": self.name, "dpi": dpi},
            )

        except Exception as e:
            logger.exception("Visual proof engine failed: %s", e)
            return EngineOutput.failure(request_id, str(e))
