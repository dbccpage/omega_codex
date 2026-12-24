"""Domain primitives — the irreducible building blocks of the Anomalon kernel."""

from anomalon_kernel.domain.primitives.linear_types import (
    CrystallizationToken,
    LinearResource,
)
from anomalon_kernel.domain.primitives.morphism import (
    ANOMALON_REGISTRY,
    IAnomalon,
    Metadata,
    Morph,
    SymmetryViolation,
    Term,
    lambda_kernel,
)
from anomalon_kernel.domain.primitives.prompt import (
    Prompt,
    PromptContext,
)
from anomalon_kernel.domain.primitives.proposition import (
    CanonicalInternalRepresentation,
)
from anomalon_kernel.domain.primitives.result import (
    Err,
    Failure,
    Ok,
    Result,
    Success,
    collect,
    pipeline,
)
from anomalon_kernel.domain.primitives.sheaf import (
    GlobalSection,
    LocalSection,
    Sheaf,
    Topology,
)
from anomalon_kernel.domain.primitives.void import (
    HardenedLambda,
    compose,
    dimap,
)
from anomalon_kernel.domain.primitives.invariant_semiring import (
    Score,
)

__all__ = [
    # Morphism primitives
    "IAnomalon",
    "Metadata",
    "Morph",
    "Term",
    "SymmetryViolation",
    "lambda_kernel",
    "ANOMALON_REGISTRY",
    # Linear type primitives
    "LinearResource",
    "CrystallizationToken",
    # Result type primitives
    "Result",
    "Ok",
    "Err",
    "Success",
    "Failure",
    "collect",
    "pipeline",
    # Void primitives
    "HardenedLambda",
    "compose",
    "dimap",
    # Prompt primitives
    "Prompt",
    "PromptContext",
    # Proposition primitives
    "CanonicalInternalRepresentation",
    # Sheaf primitives
    "Sheaf",
    "LocalSection",
    "GlobalSection",
    "Topology",
    # Score primitive
    "Score",
]
