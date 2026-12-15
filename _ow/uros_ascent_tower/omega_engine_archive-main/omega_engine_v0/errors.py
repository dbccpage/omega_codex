"""
--- yaml
title: errors
file_name: errors.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Standardized MCP error responses.

STORY-021-002 (STORY-023-004): Standardize MCP Error Responses

Provides:
- ErrorCode enum for programmatic error handling
- ErrorCategory for error classification
- MCPError dataclass for structured errors
- Helper functions to create consistent error responses
- TextContent formatters for MCP responses

Usage:
    from ..errors import MCPError, ErrorCode, error_response, not_found_error

    # Create structured error
    error = not_found_error("agent", "blackrod", suggestions=["blackrod_dev"])

    # Convert to MCP response
    return error_response(error)
"""

from dataclasses import dataclass, field
from enum import Enum
from typing import Any

from mcp.types import TextContent


class ErrorCategory(str, Enum):
    """Error categories for classification."""

    VALIDATION = "validation"  # Input validation failures
    NOT_FOUND = "not_found"  # Resource not found
    DATABASE = "database"  # Database connection/query errors
    PERMISSION = "permission"  # Authorization failures
    CONFLICT = "conflict"  # Resource conflicts (duplicates, etc.)
    INTERNAL = "internal"  # Internal server errors
    DEPENDENCY = "dependency"  # Missing dependencies
    TIMEOUT = "timeout"  # Operation timeouts


class ErrorCode(str, Enum):
    """Standardized error codes for MCP handlers.

    Naming convention: {CATEGORY}_{SPECIFIC_ERROR}
    """

    # Validation errors (1xx equivalent)
    VALIDATION_REQUIRED_FIELD = "VALIDATION_REQUIRED_FIELD"
    VALIDATION_INVALID_VALUE = "VALIDATION_INVALID_VALUE"
    VALIDATION_INVALID_FORMAT = "VALIDATION_INVALID_FORMAT"
    VALIDATION_INVALID_YAML = "VALIDATION_INVALID_YAML"
    VALIDATION_PAYLOAD_FAILED = "VALIDATION_PAYLOAD_FAILED"

    # Not found errors (4xx equivalent)
    NOT_FOUND_AGENT = "NOT_FOUND_AGENT"
    NOT_FOUND_SKILL = "NOT_FOUND_SKILL"
    NOT_FOUND_WORKFLOW = "NOT_FOUND_WORKFLOW"
    NOT_FOUND_EVALUATION = "NOT_FOUND_EVALUATION"
    NOT_FOUND_TEMPLATE = "NOT_FOUND_TEMPLATE"
    NOT_FOUND_ASSIGNMENT = "NOT_FOUND_ASSIGNMENT"

    # Database errors
    DATABASE_UNAVAILABLE = "DATABASE_UNAVAILABLE"
    DATABASE_QUERY_FAILED = "DATABASE_QUERY_FAILED"
    DATABASE_CONSTRAINT_VIOLATION = "DATABASE_CONSTRAINT_VIOLATION"

    # Permission errors
    PERMISSION_DENIED = "PERMISSION_DENIED"
    PERMISSION_REQUIRES_AUTH = "PERMISSION_REQUIRES_AUTH"

    # Conflict errors
    CONFLICT_DUPLICATE = "CONFLICT_DUPLICATE"
    CONFLICT_VERSION_MISMATCH = "CONFLICT_VERSION_MISMATCH"

    # Internal errors
    INTERNAL_ERROR = "INTERNAL_ERROR"
    INTERNAL_CONFIGURATION = "INTERNAL_CONFIGURATION"

    # Dependency errors
    DEPENDENCY_MISSING = "DEPENDENCY_MISSING"
    DEPENDENCY_UNAVAILABLE = "DEPENDENCY_UNAVAILABLE"

    # Evaluation-specific errors
    EVALUATION_MISSING_DURATION = "EVALUATION_MISSING_DURATION"
    EVALUATION_START_NOT_FOUND = "EVALUATION_START_NOT_FOUND"
    EVALUATION_INVARIANT_VIOLATED = "EVALUATION_INVARIANT_VIOLATED"


# Map error codes to categories
ERROR_CODE_CATEGORIES: dict[ErrorCode, ErrorCategory] = {
    ErrorCode.VALIDATION_REQUIRED_FIELD: ErrorCategory.VALIDATION,
    ErrorCode.VALIDATION_INVALID_VALUE: ErrorCategory.VALIDATION,
    ErrorCode.VALIDATION_INVALID_FORMAT: ErrorCategory.VALIDATION,
    ErrorCode.VALIDATION_INVALID_YAML: ErrorCategory.VALIDATION,
    ErrorCode.VALIDATION_PAYLOAD_FAILED: ErrorCategory.VALIDATION,
    ErrorCode.NOT_FOUND_AGENT: ErrorCategory.NOT_FOUND,
    ErrorCode.NOT_FOUND_SKILL: ErrorCategory.NOT_FOUND,
    ErrorCode.NOT_FOUND_WORKFLOW: ErrorCategory.NOT_FOUND,
    ErrorCode.NOT_FOUND_EVALUATION: ErrorCategory.NOT_FOUND,
    ErrorCode.NOT_FOUND_TEMPLATE: ErrorCategory.NOT_FOUND,
    ErrorCode.NOT_FOUND_ASSIGNMENT: ErrorCategory.NOT_FOUND,
    ErrorCode.DATABASE_UNAVAILABLE: ErrorCategory.DATABASE,
    ErrorCode.DATABASE_QUERY_FAILED: ErrorCategory.DATABASE,
    ErrorCode.DATABASE_CONSTRAINT_VIOLATION: ErrorCategory.DATABASE,
    ErrorCode.PERMISSION_DENIED: ErrorCategory.PERMISSION,
    ErrorCode.PERMISSION_REQUIRES_AUTH: ErrorCategory.PERMISSION,
    ErrorCode.CONFLICT_DUPLICATE: ErrorCategory.CONFLICT,
    ErrorCode.CONFLICT_VERSION_MISMATCH: ErrorCategory.CONFLICT,
    ErrorCode.INTERNAL_ERROR: ErrorCategory.INTERNAL,
    ErrorCode.INTERNAL_CONFIGURATION: ErrorCategory.INTERNAL,
    ErrorCode.DEPENDENCY_MISSING: ErrorCategory.DEPENDENCY,
    ErrorCode.DEPENDENCY_UNAVAILABLE: ErrorCategory.DEPENDENCY,
    ErrorCode.EVALUATION_MISSING_DURATION: ErrorCategory.VALIDATION,
    ErrorCode.EVALUATION_START_NOT_FOUND: ErrorCategory.NOT_FOUND,
    ErrorCode.EVALUATION_INVARIANT_VIOLATED: ErrorCategory.VALIDATION,
}


@dataclass
class MCPError:
    """Structured MCP error response.

    Attributes:
        code: Standardized error code for programmatic handling
        message: Human-readable error message
        details: Optional additional context (e.g., field names, values)
        suggestions: Optional helpful hints (e.g., similar names, valid values)
    """

    code: ErrorCode
    message: str
    details: dict[str, Any] = field(default_factory=dict)
    suggestions: list[str] = field(default_factory=list)

    @property
    def category(self) -> ErrorCategory:
        """Get error category from code."""
        return ERROR_CODE_CATEGORIES.get(self.code, ErrorCategory.INTERNAL)

    def to_dict(self) -> dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        result: dict[str, Any] = {
            "success": False,
            "error": {
                "code": self.code.value,
                "category": self.category.value,
                "message": self.message,
            },
        }
        if self.details:
            result["error"]["details"] = self.details
        if self.suggestions:
            result["error"]["suggestions"] = self.suggestions
        return result

    def to_text(self) -> str:
        """Convert to human-readable text format."""
        lines = [f"Error [{self.code.value}]: {self.message}"]
        if self.details:
            for key, value in self.details.items():
                lines.append(f"  {key}: {value}")
        if self.suggestions:
            lines.append(f"  Suggestions: {', '.join(self.suggestions)}")
        return "\n".join(lines)


# ============================================================================
# Helper functions to create common errors
# ============================================================================


def required_field_error(field_name: str) -> MCPError:
    """Create error for missing required field."""
    return MCPError(
        code=ErrorCode.VALIDATION_REQUIRED_FIELD,
        message=f"Required field missing: {field_name}",
        details={"field": field_name},
    )


def invalid_value_error(field_name: str, value: Any, valid_values: list[str] | None = None) -> MCPError:
    """Create error for invalid field value."""
    error = MCPError(
        code=ErrorCode.VALIDATION_INVALID_VALUE,
        message=f"Invalid value for {field_name}: {value}",
        details={"field": field_name, "value": str(value)},
    )
    if valid_values:
        error.suggestions = valid_values
        error.details["valid_values"] = valid_values
    return error


def not_found_error(
    resource_type: str,
    resource_id: str,
    suggestions: list[str] | None = None,
) -> MCPError:
    """Create error for resource not found.

    Args:
        resource_type: Type of resource (agent, skill, workflow, etc.)
        resource_id: Identifier of the missing resource
        suggestions: Optional similar names to suggest
    """
    code_map = {
        "agent": ErrorCode.NOT_FOUND_AGENT,
        "skill": ErrorCode.NOT_FOUND_SKILL,
        "workflow": ErrorCode.NOT_FOUND_WORKFLOW,
        "evaluation": ErrorCode.NOT_FOUND_EVALUATION,
        "template": ErrorCode.NOT_FOUND_TEMPLATE,
        "assignment": ErrorCode.NOT_FOUND_ASSIGNMENT,
    }
    code = code_map.get(resource_type.lower(), ErrorCode.NOT_FOUND_AGENT)

    error = MCPError(
        code=code,
        message=f"{resource_type.capitalize()} not found: {resource_id}",
        details={"resource_type": resource_type, "resource_id": resource_id},
    )
    if suggestions:
        error.suggestions = suggestions
        error.message += f". Did you mean: {', '.join(suggestions[:5])}?"
    return error


def database_unavailable_error() -> MCPError:
    """Create error for database unavailable."""
    return MCPError(
        code=ErrorCode.DATABASE_UNAVAILABLE,
        message="Database connection unavailable",
        details={"action": "retry_later"},
        suggestions=["Check database connection", "Verify environment variables"],
    )


def database_error(operation: str, exception: Exception) -> MCPError:
    """Create error for database operation failure."""
    return MCPError(
        code=ErrorCode.DATABASE_QUERY_FAILED,
        message=f"Database operation failed: {operation}",
        details={"operation": operation, "exception": str(exception)},
    )


def validation_error(message: str, details: dict[str, Any] | None = None) -> MCPError:
    """Create generic validation error."""
    return MCPError(
        code=ErrorCode.VALIDATION_PAYLOAD_FAILED,
        message=message,
        details=details or {},
    )


def internal_error(message: str, exception: Exception | None = None) -> MCPError:
    """Create internal error."""
    error = MCPError(
        code=ErrorCode.INTERNAL_ERROR,
        message=message,
    )
    if exception:
        error.details["exception"] = str(exception)
    return error


# ============================================================================
# Response formatters
# ============================================================================


def error_response(error: MCPError) -> list[TextContent]:
    """Convert MCPError to MCP TextContent response.

    Args:
        error: The structured error

    Returns:
        List with single TextContent containing formatted error
    """
    return [TextContent(type="text", text=error.to_text())]


def success_response(message: str, data: dict[str, Any] | None = None) -> list[TextContent]:
    """Create success response with optional data.

    Args:
        message: Success message
        data: Optional data to include

    Returns:
        List with TextContent(s) for the response
    """
    lines = [message]
    if data:
        for key, value in data.items():
            if isinstance(value, (dict, list)):
                import json

                lines.append(f"  {key}: {json.dumps(value)}")
            else:
                lines.append(f"  {key}: {value}")
    return [TextContent(type="text", text="\n".join(lines))]


# ============================================================================
# Legacy compatibility helpers
# ============================================================================


def from_legacy_dict(result: dict[str, Any]) -> MCPError | None:
    """Convert legacy {success: False, error: str} dict to MCPError.

    Args:
        result: Legacy result dict

    Returns:
        MCPError if result indicates failure, None otherwise
    """
    if result.get("success", True):
        return None

    error_msg = result.get("error", "Unknown error")
    message = result.get("message", "")

    # Try to infer error code from message
    code = ErrorCode.INTERNAL_ERROR
    if "not found" in error_msg.lower():
        if "agent" in error_msg.lower():
            code = ErrorCode.NOT_FOUND_AGENT
        elif "skill" in error_msg.lower():
            code = ErrorCode.NOT_FOUND_SKILL
        else:
            code = ErrorCode.NOT_FOUND_AGENT  # Default not found
    elif "database" in error_msg.lower() or "unavailable" in error_msg.lower():
        code = ErrorCode.DATABASE_UNAVAILABLE
    elif "invalid" in error_msg.lower():
        code = ErrorCode.VALIDATION_INVALID_VALUE
    elif "required" in error_msg.lower():
        code = ErrorCode.VALIDATION_REQUIRED_FIELD

    full_message = error_msg
    if message:
        full_message = f"{error_msg}. {message}"

    return MCPError(code=code, message=full_message)


def to_legacy_dict(error: MCPError) -> dict[str, Any]:
    """Convert MCPError to legacy dict format for backwards compatibility."""
    return {
        "success": False,
        "error": error.message,
        "error_code": error.code.value,
        "category": error.category.value,
    }
