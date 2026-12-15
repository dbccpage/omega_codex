"""
--- yaml
title: generator
file_name: generator.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/learning/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Handler Code Generator.

Generates Python handler code from graduated patterns.

Sprint 029 - STORY-029-003: Auto-generate deterministic handler
"""

from datetime import datetime, timezone
from pathlib import Path
from textwrap import dedent
from typing import TYPE_CHECKING

import structlog

if TYPE_CHECKING:
    from anomalon_kernel.application.agents.workflow.learning.config import CodeGenerationSettings
    from anomalon_kernel.application.agents.workflow.learning.pipeline import GraduationCandidate

logger = structlog.get_logger()


# Security: Path boundary validation
ALLOWED_ROOTS = [Path.cwd(), Path(__file__).resolve().parent]


def _validate_path(path: Path) -> Path:
    """Validate path is within allowed boundaries."""
    resolved = path.resolve()
    if not any(resolved.is_relative_to(root) for root in ALLOWED_ROOTS):
        raise ValueError(f"Path {path} outside allowed boundaries")
    return resolved


# Handler templates by task type
HANDLER_TEMPLATES: dict[str, str] = {
    "file_read": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    Original cost per exec: ${cost_per_exec:.4f}
    """
    from pathlib import Path
    from anomalon_kernel.application.agents.workflow.learning.generator import _validate_path

    file_path = request.input_data.get("file_path")
    if not file_path:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="file_path is required",
        )

    try:
        validated_path = _validate_path(Path(file_path))
        content = validated_path.read_text(encoding="utf-8")
        return ExecutionResult(
            request_id=request.request_id,
            status="success",
            output_data={{"content": content, "path": file_path}},
        )
    except FileNotFoundError:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"File not found: {{file_path}}",
        )
''',
    "file_write": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    """
    from pathlib import Path
    from anomalon_kernel.application.agents.workflow.learning.generator import _validate_path

    file_path = request.input_data.get("file_path")
    content = request.input_data.get("content", "")

    if not file_path:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="file_path is required",
        )

    try:
        path = _validate_path(Path(file_path))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return ExecutionResult(
            request_id=request.request_id,
            status="success",
            output_data={{"path": file_path, "bytes_written": len(content)}},
        )
    except OSError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Write failed: {{e}}",
        )
''',
    "sql_query": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    """
    query = request.input_data.get("query")
    params = request.input_data.get("params", [])

    if not query:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="query is required",
        )

    # Get connection from context
    pool = request.context.get("db_pool")
    if not pool:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="Database pool not in context",
        )

    try:
        async with pool.acquire() as conn:
            rows = await conn.fetch(query, *params)
            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{"rows": [dict(r) for r in rows], "count": len(rows)}},
            )
    except Exception as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Query failed: {{e}}",
        )
''',
    "http_get": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    """
    import httpx

    url = request.input_data.get("url")
    if not url:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="url is required",
        )

    headers = request.input_data.get("headers", {{}})
    timeout = request.input_data.get("timeout", 30.0)

    try:
        async with httpx.AsyncClient(timeout=timeout) as client:
            response = await client.get(url, headers=headers)
            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{
                    "status_code": response.status_code,
                    "body": response.text,
                    "headers": dict(response.headers),
                }},
            )
    except httpx.TimeoutException:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Request timed out after {{timeout}}s",
        )
    except httpx.RequestError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Request failed: {{e}}",
        )
''',
    "http_post": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    """
    import httpx

    url = request.input_data.get("url")
    if not url:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="url is required",
        )

    body = request.input_data.get("body", {{}})
    headers = request.input_data.get("headers", {{}})
    timeout = request.input_data.get("timeout", 30.0)

    try:
        async with httpx.AsyncClient(timeout=timeout) as client:
            response = await client.post(url, json=body, headers=headers)
            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{
                    "status_code": response.status_code,
                    "response_body": response.text,
                }},
            )
    except httpx.TimeoutException:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Request timed out after {{timeout}}s",
        )
    except httpx.RequestError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Request failed: {{e}}",
        )
''',
    "json_validate": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    """
    import jsonschema

    data = request.input_data.get("data")
    schema = request.input_data.get("schema")

    if data is None:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="data is required",
        )

    if schema is None:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="schema is required",
        )

    errors = []
    try:
        validator = jsonschema.Draft7Validator(schema)
        for error in validator.iter_errors(data):
            errors.append({{
                "path": list(error.absolute_path),
                "message": error.message,
            }})
        return ExecutionResult(
            request_id=request.request_id,
            status="success",
            output_data={{
                "valid": len(errors) == 0,
                "errors": errors,
            }},
        )
    except jsonschema.SchemaError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Invalid schema: {{e.message}}",
        )
''',
    "glob_search": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    """
    from pathlib import Path
    from anomalon_kernel.application.agents.workflow.learning.generator import _validate_path

    pattern = request.input_data.get("pattern")
    if not pattern:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="pattern is required",
        )

    root_dir = request.input_data.get("root_dir", ".")
    max_results = request.input_data.get("max_results", 100)

    try:
        root = _validate_path(Path(root_dir))
        if not root.exists():
            return ExecutionResult(
                request_id=request.request_id,
                status="error",
                output_data={{}},
                error_message=f"Root directory not found: {{root_dir}}",
            )

        matches = []
        for match in root.glob(pattern):
            if len(matches) >= max_results:
                break
            matches.append(str(match))

        return ExecutionResult(
            request_id=request.request_id,
            status="success",
            output_data={{
                "matches": matches,
                "count": len(matches),
                "truncated": len(matches) >= max_results,
            }},
        )
    except ValueError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Invalid pattern: {{e}}",
        )
''',
    "grep_content": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}
    """
    import re
    from pathlib import Path
    from anomalon_kernel.application.agents.workflow.learning.generator import _validate_path

    pattern = request.input_data.get("pattern")
    path = request.input_data.get("path")

    if not pattern:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="pattern is required",
        )

    if not path:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="path is required",
        )

    max_results = request.input_data.get("max_results", 100)
    max_file_size = 1024 * 1024  # 1MB limit

    try:
        regex = re.compile(pattern)
    except re.error as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Invalid regex: {{e}}",
        )

    matches = []
    target = _validate_path(Path(path))

    if not target.exists():
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Path not found: {{path}}",
        )

    files = [target] if target.is_file() else list(target.rglob("*"))

    for file_path in files:
        if len(matches) >= max_results:
            break
        if not file_path.is_file():
            continue
        if file_path.stat().st_size > max_file_size:
            continue

        try:
            content = file_path.read_text(encoding="utf-8", errors="ignore")
            for line_num, line in enumerate(content.splitlines(), 1):
                if len(matches) >= max_results:
                    break
                if regex.search(line):
                    matches.append({{
                        "file": str(file_path),
                        "line": line_num,
                        "content": line.strip()[:200],
                    }})
        except (OSError, UnicodeDecodeError):
            continue

    return ExecutionResult(
        request_id=request.request_id,
        status="success",
        output_data={{
            "matches": matches,
            "count": len(matches),
            "truncated": len(matches) >= max_results,
        }},
    )
''',
    "shell_readonly": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}

    Safety: Only allows read-only commands from allowlist.
    """
    import asyncio
    import shlex

    command = request.input_data.get("command")
    args = request.input_data.get("args", [])

    if not command:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="command is required",
        )

    # Allowlist of read-only commands
    allowlist = {{
        "git": {{"status", "log", "diff", "branch", "show", "ls-files", "remote"}},
        "ls": set(),
        "cat": set(),
        "head": set(),
        "tail": set(),
        "wc": set(),
        "find": set(),
        "grep": set(),
        "which": set(),
        "pwd": set(),
        "echo": set(),
    }}

    # Parse command
    parts = command.split()
    if not parts:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="Empty command",
        )

    base_cmd = parts[0]
    subcommand = parts[1] if len(parts) > 1 else None

    # Validate against allowlist
    if base_cmd not in allowlist:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Command not allowed: {{base_cmd}}. Allowed: {{list(allowlist.keys())}}",
        )

    allowed_subs = allowlist[base_cmd]
    if allowed_subs and subcommand and subcommand not in allowed_subs:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Subcommand not allowed: {{base_cmd}} {{subcommand}}",
        )

    # Build full command as list (not shell string) for security
    full_cmd = [base_cmd] + parts[1:] + args
    timeout = request.input_data.get("timeout", 30)

    try:
        proc = await asyncio.create_subprocess_exec(
            *full_cmd,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        stdout, stderr = await asyncio.wait_for(proc.communicate(), timeout=timeout)

        return ExecutionResult(
            request_id=request.request_id,
            status="success",
            output_data={{
                "stdout": stdout.decode("utf-8", errors="replace"),
                "stderr": stderr.decode("utf-8", errors="replace"),
                "returncode": proc.returncode,
            }},
        )
    except asyncio.TimeoutError:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Command timed out after {{timeout}}s",
        )
    except OSError as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Command failed: {{e}}",
        )
''',
    "cache_lookup": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}

    Requires cache_client in request.context (Redis or compatible).
    """
    operation = request.input_data.get("operation")
    key = request.input_data.get("key")

    if not operation:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="operation is required (get/set/delete)",
        )

    if not key:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="key is required",
        )

    if operation not in ("get", "set", "delete"):
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Invalid operation: {{operation}}. Must be get/set/delete",
        )

    cache = request.context.get("cache_client")
    if not cache:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message="cache_client not in context",
        )

    try:
        if operation == "get":
            value = await cache.get(key)
            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{"value": value, "found": value is not None}},
            )

        elif operation == "set":
            value = request.input_data.get("value")
            ttl = request.input_data.get("ttl")

            if ttl:
                await cache.setex(key, ttl, value)
            else:
                await cache.set(key, value)

            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{"success": True}},
            )

        elif operation == "delete":
            deleted = await cache.delete(key)
            return ExecutionResult(
                request_id=request.request_id,
                status="success",
                output_data={{"deleted": bool(deleted)}},
            )

    except Exception as e:
        return ExecutionResult(
            request_id=request.request_id,
            status="error",
            output_data={{}},
            error_message=f"Cache operation failed: {{e}}",
        )
''',
    "default": '''
async def handle_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
    """Graduated handler for {task_type} pattern.

    Pattern signature: {pattern_signature}
    Graduated: {graduation_date}
    Original occurrences: {occurrences}

    NOTE: This is a placeholder. Manual implementation required.
    """
    # TODO: Implement handler logic based on sample inputs/outputs
    # Sample inputs: {sample_inputs}
    # Sample outputs: {sample_outputs}

    return ExecutionResult(
        request_id=request.request_id,
        status="error",
        output_data={{}},
        error_message="Handler not implemented - manual review required",
    )
''',
}

# Test template
TEST_TEMPLATE = '''
"""Tests for graduated handler: {safe_name}

Auto-generated by Learning Loop graduation pipeline.
Graduated: {graduation_date}
"""

import pytest
from anomalon_kernel.agents.workflow.dispatch.types import ExecutionRequest


class TestGraduated{pascal_name}:
    """Tests for {task_type} graduated handler."""

    @pytest.fixture
    def request_factory(self):
        """Create test execution requests."""
        def factory(**kwargs):
            defaults = {{
                "request_id": "test-001",
                "task_type": "{task_type}",
                "input_data": {{}},
                "context": {{}},
            }}
            defaults.update(kwargs)
            return ExecutionRequest(**defaults)
        return factory

    @pytest.mark.asyncio
    async def test_basic_execution(self, request_factory):
        """Test basic handler execution."""
        from {module_path} import handle_{safe_name}

        request = request_factory(input_data={sample_input})
        result = await handle_{safe_name}(request)

        assert result.request_id == "test-001"
        # Add specific assertions based on expected output

    @pytest.mark.asyncio
    async def test_missing_required_field(self, request_factory):
        """Test handling of missing required fields."""
        from {module_path} import handle_{safe_name}

        request = request_factory(input_data={{}})
        result = await handle_{safe_name}(request)

        assert result.status == "error"
        assert result.error_message is not None
'''


def _make_safe_name(task_type: str, signature: str) -> str:
    """Create a safe Python identifier from task type and signature."""
    safe = task_type.replace("-", "_").replace(".", "_").lower()
    return f"{safe}_{signature[:8]}"


def _make_pascal_case(name: str) -> str:
    """Convert snake_case to PascalCase."""
    return "".join(word.capitalize() for word in name.split("_"))


async def generate_handler_code(
    candidate: "GraduationCandidate",
    settings: "CodeGenerationSettings",
) -> tuple[str, str]:
    """Generate handler code for a graduated pattern.

    Args:
        candidate: The graduation candidate
        settings: Code generation settings

    Returns:
        Tuple of (handler_code, test_code)
    """
    safe_name = _make_safe_name(candidate.task_type, candidate.pattern_signature)
    pascal_name = _make_pascal_case(safe_name)
    graduation_date = datetime.now(timezone.utc).isoformat()

    # Get template for task type, or default
    template = HANDLER_TEMPLATES.get(
        candidate.task_type,
        HANDLER_TEMPLATES["default"],
    )

    # Format handler code
    handler_code = _generate_handler_file(
        template=template,
        safe_name=safe_name,
        candidate=candidate,
        graduation_date=graduation_date,
        settings=settings,
    )

    # Generate test code if enabled
    test_code = ""
    if settings.include_tests:
        test_code = _generate_test_file(
            safe_name=safe_name,
            pascal_name=pascal_name,
            candidate=candidate,
            graduation_date=graduation_date,
            settings=settings,
        )

    logger.info(
        "graduation_code_generated",
        task_type=candidate.task_type,
        pattern=candidate.pattern_signature,
        handler_lines=len(handler_code.splitlines()),
        test_lines=len(test_code.splitlines()) if test_code else 0,
    )

    return handler_code, test_code


def _generate_handler_file(
    template: str,
    safe_name: str,
    candidate: "GraduationCandidate",
    graduation_date: str,
    settings: "CodeGenerationSettings",
) -> str:
    """Generate complete handler file with imports and registration."""
    # Format the handler function
    handler_func = template.format(
        safe_name=safe_name,
        task_type=candidate.task_type,
        pattern_signature=candidate.pattern_signature,
        graduation_date=graduation_date,
        occurrences=candidate.occurrences,
        cost_per_exec=candidate.estimated_cost_per_exec,
        sample_inputs=repr(candidate.sample_inputs[:2]) if candidate.sample_inputs else "[]",
        sample_outputs=repr(candidate.sample_outputs[:2]) if candidate.sample_outputs else "[]",
    )

    # Build complete file
    file_content = dedent(f'''
        """Graduated Handler: {candidate.task_type}

        Auto-generated by Learning Loop graduation pipeline.
        Pattern signature: {candidate.pattern_signature}
        Graduated: {graduation_date}

        DO NOT EDIT MANUALLY unless you know what you're doing.
        Changes may be overwritten by future graduations.

        Sprint 029 - Learning Loop
        """

        from anomalon_kernel.agents.workflow.dispatch.types import (
            ExecutionRequest,
            ExecutionResult,
        )
        from anomalon_kernel.agents.workflow.dispatch.deterministic import executor

        {handler_func.strip()}

        # Register with deterministic executor
        @executor.register("{candidate.task_type}", pattern="{candidate.pattern_signature}")
        async def registered_{safe_name}(request: ExecutionRequest) -> ExecutionResult:
            """Registered wrapper for graduated handler."""
            return await handle_{safe_name}(request)
    ''').strip()

    return file_content + "\n"


def _generate_test_file(
    safe_name: str,
    pascal_name: str,
    candidate: "GraduationCandidate",
    graduation_date: str,
    settings: "CodeGenerationSettings",
) -> str:
    """Generate test file for graduated handler."""
    # Get sample input for test
    sample_input = {}
    if candidate.sample_inputs:
        sample_input = candidate.sample_inputs[0]

    # Determine module path
    module_path = (
        settings.output_dir.replace("/", ".")
        + f".{settings.handler_prefix}{candidate.task_type}_{candidate.pattern_signature[:8]}"
    )

    test_content = TEST_TEMPLATE.format(
        safe_name=safe_name,
        pascal_name=pascal_name,
        task_type=candidate.task_type,
        graduation_date=graduation_date,
        module_path=module_path,
        sample_input=repr(sample_input),
    )

    return dedent(test_content).strip() + "\n"


async def generate_handler_from_samples(
    task_type: str,
    pattern_signature: str,
    sample_inputs: list[dict],
    sample_outputs: list[dict],
    settings: "CodeGenerationSettings",
) -> tuple[str, str]:
    """Generate handler code from sample inputs/outputs.

    This is a simplified version for manual graduation.

    Args:
        task_type: Type of task
        pattern_signature: Pattern signature
        sample_inputs: Sample input data
        sample_outputs: Sample output data
        settings: Code generation settings

    Returns:
        Tuple of (handler_code, test_code)
    """
    from anomalon_kernel.application.agents.workflow.learning.pipeline import GraduationCandidate

    # Create a synthetic candidate
    candidate = GraduationCandidate(
        pattern_signature=pattern_signature,
        task_type=task_type,
        occurrences=0,  # Manual graduation
        success_rate=1.0,
        avg_tokens_in=0,
        avg_tokens_out=0,
        avg_duration_ms=0,
        estimated_cost_per_exec=0.0,
        last_occurrence=datetime.now(timezone.utc),
        sample_inputs=sample_inputs,
        sample_outputs=sample_outputs,
        complexity_score=1,
    )

    return await generate_handler_code(candidate, settings)
