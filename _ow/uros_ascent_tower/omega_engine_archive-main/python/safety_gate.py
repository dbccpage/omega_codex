"""
--- yaml
title: safety_gate
file_name: safety_gate.py
file_location: ~/anomalon/anomalon_kernel/engines/codegen/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Final

import structlog

logger: Final = structlog.get_logger(__name__)


class ValidationError(Exception):
    """Raised when generated code fails validation."""


class SafetyGate:
    """Validates generated code and prevents unsafe operations.

    Responsibilities:
    - AST validation (code must parse)
    - Compilation check (code must compile)
    - Name collision detection (don't overwrite existing files)
    - Rollback support (undo file writes on failure)

    Constraints:
    - Always validate before writing to disk
    - Track file writes for potential rollback
    - Log all validation failures
    """

    __slots__ = ("_workspace_root",)

    def __init__(self, workspace_root: Path | None = None) -> None:
        self._workspace_root: Final = (workspace_root or Path.cwd()).resolve()

    def _resolve_target_path(self, target: Path) -> Path:
        """Resolve a target path and ensure it stays within the workspace root.

        Parameters
        ----------
        target:
            Target path for a generated file. May be absolute or relative.

        Returns
        -------
        Path
            The resolved absolute path, guaranteed to be under the workspace root.

        Raises
        ------
        ValidationError
            If the resolved path is outside the workspace root.
        """
        workspace_root = self._workspace_root

        # If the target is relative, interpret it relative to the workspace root.
        if not target.is_absolute():
            candidate = (workspace_root / target).resolve()
        else:
            candidate = target.resolve()

        try:
            # Will raise ValueError if candidate is not within workspace_root.
            candidate.relative_to(workspace_root)
        except ValueError as exc:
            logger.error(
                "safety_gate_path_outside_workspace",
                target=str(target),
                resolved=str(candidate),
                workspace_root=str(workspace_root),
            )
            raise ValidationError(
                f"Target path {candidate!s} is outside the workspace root {workspace_root!s}"
            ) from exc

        return candidate

    def validate_target_path(self, target: Path) -> Path:
        """Validate that a target path is confined to the workspace root.

        This method should be used before performing any filesystem writes for
        generated code. It returns the resolved absolute path if it is safe,
        otherwise raises :class:`ValidationError`.
        """
        return self._resolve_target_path(target)
    def validate_ast(self, code: str, context: str = "generated") -> None:
        """Validate that code parses as valid Python AST.

        Parameters
        ----------
        code:
            Python source code to validate.
        context:
            Context string for error messages (e.g., "domain", "engine").

        Raises
        ------
        ValidationError:
            If code fails to parse.
        """
        try:
            ast.parse(code)
        except SyntaxError as e:
            error_msg = f"{context} code has syntax error: {e}"
            logger.error("safety_gate_ast_validation_failed", context=context, error=str(e))
            raise ValidationError(error_msg) from e

    def validate_compilation(self, code: str, context: str = "generated") -> None:
        """Validate that code compiles without errors.

        Parameters
        ----------
        code:
            Python source code to validate.
        context:
            Context string for error messages.

        Raises
        ------
        ValidationError:
            If code fails to compile.
        """
        try:
            compile(code, f"<{context}>", "exec")
        except Exception as e:  # noqa: BLE001
            error_msg = f"{context} code failed to compile: {e!r}"
            logger.error("safety_gate_compilation_failed", context=context, error=str(e))
            raise ValidationError(error_msg) from e

    def check_name_collision(self, file_path: Path) -> None:
        """Check if file already exists (name collision).

        Parameters
        ----------
        file_path:
            Path to check for existing file.

        Raises
        ------
        ValidationError:
            If file already exists.
        """
        if file_path.exists():
            error_msg = f"File already exists: {file_path}"
            logger.error("safety_gate_name_collision", file_path=str(file_path))
            raise ValidationError(error_msg)

    def validate_all(
        self,
        code_artifacts: dict[str, str],
        file_paths: dict[str, Path],
    ) -> None:
        """Run all validation checks on generated code.

        Parameters
        ----------
        code_artifacts:
            Dict mapping context names (domain, engine, test) to code strings.
        file_paths:
            Dict mapping context names to target file paths.

        Raises
        ------
        ValidationError:
            If any validation check fails.
        """
        # Phase 1: AST and compilation validation
        for context, code in code_artifacts.items():
            self.validate_ast(code, context)
            self.validate_compilation(code, context)

        # Phase 2: Name collision detection
        for _context, path in file_paths.items():
            self.check_name_collision(path)

        logger.info("safety_gate_validation_passed", artifacts=list(code_artifacts.keys()))

    def rollback(self, file_paths: list[Path]) -> None:
        """Remove files written during a failed generation attempt.

        Parameters
        ----------
        file_paths:
            List of file paths to delete.

        Notes
        -----
        Only deletes files if they exist. Logs each deletion for audit trail.
        """
        for path in file_paths:
            if path.exists():
                try:
                    path.unlink()
                    logger.info("safety_gate_rollback_deleted", file_path=str(path))
                except OSError as e:
                    logger.error(
                        "safety_gate_rollback_failed",
                        file_path=str(path),
                        error=str(e),
                    )


__all__ = ["SafetyGate", "ValidationError"]
