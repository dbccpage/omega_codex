"""
--- yaml
title: schemas
file_name: schemas.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/schemas.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Pydantic Schemas for Skills Management

These schemas provide type-safe validation for JSONB columns and API requests/responses.
"""

from datetime import datetime
from enum import Enum
from typing import Any, Dict, List, Optional

from pydantic import BaseModel, Field, RootModel, field_validator


class SkillCategory(str, Enum):
    """Skill category enumeration."""

    CORE = "core"
    DOMAIN = "domain"
    TECHNICAL = "technical"


class Proficiency(str, Enum):
    """Skill proficiency levels."""

    BASIC = "basic"
    PROFICIENT = "proficient"
    EXPERT = "expert"


class InvocationStatus(str, Enum):
    """Skill invocation status."""

    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    FAILED = "failed"


class GateSeverity(str, Enum):
    """Quality gate severity."""

    REQUIRED = "required"
    RECOMMENDED = "recommended"
    OPTIONAL = "optional"


# ========================================
# JSONB Schema Models
# ========================================


class SkillStep(BaseModel):
    """Individual step in a skill execution process."""

    step: int = Field(..., ge=1, description="Step number (1-indexed)")
    name: str = Field(..., min_length=1, description="Step name")
    description: Optional[str] = Field(None, description="Detailed description")
    actions: List[str] = Field(..., min_length=1, description="Actions to perform")
    expected_output: Optional[str] = Field(None, description="Expected output/result")
    validation: Optional[str] = Field(None, description="How to validate this step")

    @field_validator("actions")
    @classmethod
    def validate_actions(cls, v: List[str]) -> List[str]:
        """Ensure actions list is not empty."""
        if not v:
            raise ValueError("Actions list cannot be empty")
        return v


class SkillSteps(RootModel[List[SkillStep]]):
    """Array of skill steps (stored in JSONB)."""

    root: List[SkillStep] = Field(..., min_length=1)

    @field_validator("root")
    @classmethod
    def validate_steps(cls, v: List[SkillStep]) -> List[SkillStep]:
        """Validate step sequence."""
        if not v:
            raise ValueError("Skills must have at least one step")

        # Validate step numbers are sequential starting from 1
        expected_steps = list(range(1, len(v) + 1))
        actual_steps = [step.step for step in v]

        if actual_steps != expected_steps:
            raise ValueError(f"Steps must be sequential starting from 1. Expected {expected_steps}, got {actual_steps}")

        return v


class QualityGate(BaseModel):
    """Individual quality gate definition."""

    gate_id: str = Field(..., min_length=1, description="Unique gate identifier")
    description: str = Field(..., min_length=1, description="What this gate checks")
    criteria: Dict[str, Any] = Field(..., description="Criteria for passing gate")
    severity: GateSeverity = Field(GateSeverity.REQUIRED, description="Gate severity level")

    @field_validator("criteria")
    @classmethod
    def validate_criteria(cls, v: Dict[str, Any]) -> Dict[str, Any]:
        """Ensure criteria is not empty."""
        if not v:
            raise ValueError("Criteria cannot be empty")
        return v


class QualityGates(BaseModel):
    """Quality gate definitions (stored in JSONB)."""

    gates: List[QualityGate] = Field(..., min_length=1, description="List of gates")
    min_gates_passed: Optional[int] = Field(None, ge=0, description="Minimum gates that must pass")

    @field_validator("gates")
    @classmethod
    def validate_gates(cls, v: List[QualityGate]) -> List[QualityGate]:
        """Ensure at least one gate exists."""
        if not v:
            raise ValueError("Must have at least one quality gate")
        return v

    @field_validator("min_gates_passed")
    @classmethod
    def validate_min_gates(cls, v: Optional[int], info) -> Optional[int]:
        """Ensure min_gates_passed doesn't exceed total gates."""
        if v is not None and "gates" in info.data:
            total_gates = len(info.data["gates"])
            if v > total_gates:
                raise ValueError(f"min_gates_passed ({v}) cannot exceed total gates ({total_gates})")
        return v


class SkillExample(BaseModel):
    """Example execution of a skill."""

    example_id: str = Field(..., min_length=1, description="Unique example ID")
    scenario: str = Field(..., min_length=1, description="Scenario description")
    context: Optional[str] = Field(None, description="Additional context")
    execution: List[Dict[str, Any]] = Field(..., min_length=1, description="Execution steps/trace")
    outcome: Optional[str] = Field(None, description="Result/outcome")
    notes: Optional[str] = Field(None, description="Additional notes")


class SkillExamples(RootModel[List[SkillExample]]):
    """Array of skill examples (stored in JSONB)."""

    root: List[SkillExample]


class StepsCompleted(BaseModel):
    """Steps completed during invocation (stored in JSONB)."""

    steps: List[int] = Field(..., description="List of completed step numbers")
    skipped: Optional[List[int]] = Field(None, description="Skipped steps")
    failed: Optional[List[int]] = Field(None, description="Failed steps")
    notes: Optional[Dict[int, str]] = Field(None, description="Notes per step")


class SelfEvaluation(BaseModel):
    """Agent self-evaluation after skill execution (stored in JSONB)."""

    confidence: float = Field(..., ge=0.0, le=1.0, description="Confidence score")
    quality_assessment: Optional[str] = Field(None, description="Quality assessment")
    improvements: Optional[List[str]] = Field(None, description="Suggested improvements")
    challenges: Optional[List[str]] = Field(None, description="Challenges encountered")


class IssuesFound(BaseModel):
    """Issues discovered during skill execution (stored in JSONB)."""

    issues: List[Dict[str, Any]] = Field(..., description="List of issues")
    severity_counts: Optional[Dict[str, int]] = Field(None, description="Count by severity")
    categories: Optional[Dict[str, int]] = Field(None, description="Count by category")


# ========================================
# API Request/Response Models
# ========================================


class SkillDefinitionBase(BaseModel):
    """Base skill definition fields."""

    skill_name: str = Field(..., min_length=1, max_length=200)
    category: SkillCategory
    subcategory: Optional[str] = Field(None, max_length=50)
    version: str = Field(..., pattern=r"^\d+\.\d+$")
    description: str = Field(..., min_length=1)
    complexity: int = Field(..., ge=1, le=5)
    requires_capabilities_primary: int = Field(0, ge=0)
    requires_capabilities_extended: int = Field(0, ge=0)
    requires_tools: int = Field(0, ge=0)
    steps: List[SkillStep] = Field(..., min_length=1)
    quality_gates: QualityGates
    examples: Optional[List[SkillExample]] = None
    related_skills: Optional[List[str]] = None
    file_path: Optional[str] = None


class CreateSkillRequest(SkillDefinitionBase):
    """Request to create a new skill."""

    skill_id: str = Field(..., min_length=1, max_length=100, pattern=r"^[a-z_][a-z0-9_.]*$")


class UpdateSkillRequest(BaseModel):
    """Request to update a skill (all fields optional)."""

    skill_name: Optional[str] = Field(None, min_length=1, max_length=200)
    description: Optional[str] = Field(None, min_length=1)
    complexity: Optional[int] = Field(None, ge=1, le=5)
    steps: Optional[List[SkillStep]] = Field(None, min_length=1)
    quality_gates: Optional[QualityGates] = None
    examples: Optional[List[SkillExample]] = None


class SkillDefinitionResponse(SkillDefinitionBase):
    """Full skill definition response."""

    skill_id: str
    created_at: datetime
    updated_at: datetime

    class Config:
        from_attributes = True


class AssignSkillRequest(BaseModel):
    """Request to assign skill to agent."""

    agent_id: int = Field(..., gt=0)
    skill_id: str = Field(..., min_length=1)
    proficiency: Proficiency = Proficiency.BASIC


class UnassignSkillRequest(BaseModel):
    """Request to remove skill from agent."""

    agent_id: int = Field(..., gt=0)
    skill_id: str = Field(..., min_length=1)


class AgentSkillResponse(BaseModel):
    """Agent-skill assignment response."""

    agent_id: int
    skill_id: str
    assigned_at: datetime
    proficiency: Proficiency
    last_used_at: Optional[datetime] = None
    times_invoked: int
    success_rate: Optional[float] = None

    class Config:
        from_attributes = True


class AgentSkillWithMetrics(AgentSkillResponse):
    """Agent-skill with full metrics."""

    skill_definition: SkillDefinitionResponse
    metrics: "AgentSkillMetricsResponse"


class StartInvocationRequest(BaseModel):
    """Request to start skill invocation."""

    agent_id: int = Field(..., gt=0)
    skill_id: str = Field(..., min_length=1)
    activity_id: Optional[int] = None


class CompleteInvocationRequest(BaseModel):
    """Request to complete skill invocation."""

    status: InvocationStatus = Field(..., description="Completion status")
    steps_completed: StepsCompleted
    quality_gates_passed: bool
    execution_time_seconds: int = Field(..., ge=0)
    self_evaluation: Optional[SelfEvaluation] = None
    issues_found: Optional[IssuesFound] = None


class SkillInvocationResponse(BaseModel):
    """Skill invocation response."""

    invocation_id: int
    agent_id: int
    skill_id: str
    activity_id: Optional[int] = None
    started_at: datetime
    completed_at: Optional[datetime] = None
    status: InvocationStatus
    steps_completed: Optional[Dict[str, Any]] = None
    quality_gates_passed: Optional[bool] = None
    execution_time_seconds: Optional[int] = None
    self_evaluation: Optional[Dict[str, Any]] = None
    issues_found: Optional[Dict[str, Any]] = None

    class Config:
        from_attributes = True


class SkillMetricsResponse(BaseModel):
    """Aggregate metrics for a skill."""

    skill_id: str
    total_invocations: int
    success_rate: float
    avg_execution_time: float
    quality_gate_pass_rate: float
    unique_agents: int


class AgentSkillMetricsResponse(BaseModel):
    """Metrics for specific agent-skill combination."""

    agent_id: int
    skill_id: str
    invocations: int
    success_rate: float
    avg_execution_time: float
    quality_gate_pass_rate: float
    last_used_at: Optional[datetime] = None


class ParseSkillRequest(BaseModel):
    """Request to parse skill markdown."""

    markdown_content: str = Field(..., min_length=1)
    validate_skill: bool = True


class ImportSkillRequest(BaseModel):
    """Request to import skill from file."""

    file_path: str = Field(..., min_length=1)
    skip_existing: bool = True


class SkillListResponse(BaseModel):
    """Paginated list of skills."""

    skills: List[SkillDefinitionResponse]
    total: int
    limit: int
    offset: int


class InvocationListResponse(BaseModel):
    """Paginated list of invocations."""

    invocations: List[SkillInvocationResponse]
    total: int


class ParsedSkillResponse(BaseModel):
    """Parsed skill data from markdown."""

    metadata: Dict[str, Any]
    steps: List[SkillStep]
    quality_gates: QualityGates
    examples: Optional[List[SkillExample]] = None
