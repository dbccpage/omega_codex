"""Finite reference implementation for *Local Green, Global Red III*.

The module implements the paper's actual finite objects: binary verdict
defects, the sample identity, an explicit boundary-bijection audit for path
composition, and evaluator descent through computed quotient classes.  It
does not turn declared Boolean gates into theorem evidence.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from enum import Enum
from fractions import Fraction
import math
from typing import Callable, Hashable, Iterable, Mapping, Sequence, TypeVar


class InvalidVerdictError(ValueError):
    """A purported evaluator verdict was not the integer 0 or 1."""


class InvariantViolationError(RuntimeError):
    """A derived finite identity disagreed with its defining arithmetic."""


class NumericalRefusalError(InvariantViolationError):
    """Numerical evaluation produced overflow, underflow, or an unresolved value.

    A float zero created by underflow is not an exact mathematical zero.
    """


class PathDataError(ValueError):
    """Finite path data were malformed or ambiguously identified."""


class CompositionHypothesisError(ValueError):
    """At least one computed path-composition hypothesis failed."""


class QuotientDescentError(ValueError):
    """An evaluator varied inside a computed equivalence class."""


class ObservationChangedError(ValueError):
    """A fixed-observation comparison was requested for different triples."""


class DetectorAdequacyError(ValueError):
    """A finite output sample cannot even witness a nonconstant evaluator."""


EXACT_HYPOTHESES_HOLD = "EXACT_HYPOTHESES_HOLD"
NUMERICAL_AGREEMENT = "NUMERICAL_AGREEMENT"
NUMERICAL_UNDERFLOW = "NUMERICAL_UNDERFLOW"
NUMERICAL_OVERFLOW = "NUMERICAL_OVERFLOW"
NUMERICAL_UNRESOLVED = "NUMERICAL_UNRESOLVED"
NUMERICAL_DISAGREEMENT = "NUMERICAL_DISAGREEMENT"
HYPOTHESES_FAILED = "HYPOTHESES_FAILED"
CONTEXT_DESCRIPTIVE = "descriptive"
CONTEXT_SCHEMA_VALIDATED = "schema_validated"
_NUMERICAL_RELATIVE_TOLERANCE = 1e-12
_NUMERICAL_ABSOLUTE_TOLERANCE = 1e-12


class DefectSign(str, Enum):
    """The three possible signs of a binary evaluator defect."""

    NEGATIVE = "negative"
    ZERO = "zero"
    POSITIVE = "positive"


def _require_binary(name: str, value: int) -> None:
    if type(value) is not int or value not in (0, 1):
        raise InvalidVerdictError(f"{name} must be the integer 0 or 1, got {value!r}")


def classify_defect(delta: int) -> DefectSign:
    """Classify an arbitrary signed integer as negative, zero, or positive.

    Binary evaluator defects lie in ``{-1, 0, 1}``. This function does not
    enforce that restriction.
    """

    if delta < 0:
        return DefectSign.NEGATIVE
    if delta > 0:
        return DefectSign.POSITIVE
    return DefectSign.ZERO


@dataclass(frozen=True)
class EvaluatorVerdictTriple:
    """Local verdicts ``e1``, ``e2`` and composite verdict ``eg``."""

    e1: int
    e2: int
    eg: int

    def __post_init__(self) -> None:
        _require_binary("e1", self.e1)
        _require_binary("e2", self.e2)
        _require_binary("eg", self.eg)

    @property
    def local_product(self) -> int:
        return self.e1 * self.e2

    @property
    def evaluator_defect(self) -> int:
        return self.eg - self.local_product

    @property
    def defect_sign(self) -> DefectSign:
        return classify_defect(self.evaluator_defect)

    @property
    def is_local_green_global_red(self) -> bool:
        return (self.e1, self.e2, self.eg) == (1, 1, 0)


@dataclass(frozen=True)
class AggregateAudit:
    """Exact integer totals for one finite sample."""

    global_sum: int
    local_product_sum: int
    defect_sum: int
    pointwise_defects: tuple[int, ...]

    @property
    def n_negative(self) -> int:
        """Count of negative defects Delta_E = -1 (N_-)."""
        return sum(1 for defect in self.pointwise_defects if defect == -1)

    @property
    def n_positive(self) -> int:
        """Count of positive defects Delta_E = +1 (N_+)."""
        return sum(1 for defect in self.pointwise_defects if defect == 1)

    @property
    def disagreement_count(self) -> int:
        """Disagreement count M = N_+ + N_- = sum |Delta_i|.

        M = 0 certifies pointwise agreement on the observed sample.
        """
        return sum(abs(defect) for defect in self.pointwise_defects)

    @property
    def has_aggregate_cancellation(self) -> bool:
        return self.defect_sum == 0 and self.disagreement_count > 0


def audit_sample(samples: Iterable[EvaluatorVerdictTriple]) -> AggregateAudit:
    """Compute the finite identity ``sum(eg) - sum(e1*e2) = sum(defect)``."""

    sample = tuple(samples)
    global_sum = sum(item.eg for item in sample)
    local_sum = sum(item.local_product for item in sample)
    pointwise = tuple(item.evaluator_defect for item in sample)
    defect_sum = sum(pointwise)
    if global_sum - local_sum != defect_sum:
        raise InvariantViolationError(
            f"finite identity failed: {global_sum} - {local_sum} != {defect_sum}"
        )
    return AggregateAudit(global_sum, local_sum, defect_sum, pointwise)


PHONE_SAMPLE = (
    EvaluatorVerdictTriple(1, 1, 1),
    EvaluatorVerdictTriple(1, 1, 0),
    EvaluatorVerdictTriple(1, 1, 0),
    EvaluatorVerdictTriple(0, 1, 0),
    EvaluatorVerdictTriple(0, 0, 0),
)


def phone_test() -> AggregateAudit:
    """Replay the five archived triples with totals ``(1, 3, -2)``."""

    result = audit_sample(PHONE_SAMPLE)
    if (result.global_sum, result.local_product_sum, result.defect_sum) != (1, 3, -2):
        raise InvariantViolationError("the fixed five-trace totals changed")
    return result


def _require_name(label: str, value: str) -> None:
    if not isinstance(value, str) or not value.strip():
        raise PathDataError(f"{label} must be a nonempty string")


def _exact_value_is_negative(value: int | float | Fraction | Decimal) -> bool:
    """Return the sign in the value's own domain, before float conversion.

    ``Fraction(-1, 10**400)`` is negative, but ``float`` of that rational is
    ``-0.0``, and ``-0.0 < 0`` is false. The sign test must not use that image.
    """

    if isinstance(value, float) and math.isnan(value):
        return False
    return value < 0


def _require_nonnegative_finite(label: str, value: object) -> None:
    if isinstance(value, bool) or not isinstance(value, (int, float, Fraction, Decimal)):
        raise PathDataError(f"{label} must be a finite nonnegative number")
    if _exact_value_is_negative(value):
        raise PathDataError(f"{label} must be a finite nonnegative number")
    try:
        val_float = float(value)
    except OverflowError as err:
        raise PathDataError(f"{label} must be a finite nonnegative number") from err
    if not math.isfinite(val_float):
        raise PathDataError(f"{label} must be a finite nonnegative number")


def _to_exact_rational(
    value: int | float | Fraction | Decimal, label: str
) -> Fraction:
    """Convert an admitted cost or mass to an exact rational representation.

    Exact integers, Fractions, and Decimals are converted without loss.
    Floating-point values are converted via their decimal string representation
    to preserve exact values declared as decimal numbers (e.g. 0.4, 0.2, 0.08)
    as well as exact dyadic/scientific values without floating-point truncation.
    """
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, (float, Decimal)):
        return Fraction(str(value))
    raise PathDataError(f"{label} has unsupported type {type(value)!r}")


@dataclass(frozen=True)
class PathSegment:
    """One admitted path segment, including its evaluated weight data."""

    identifier: str
    source: str
    target: str
    cost: float | int | Fraction | Decimal
    verdict: int
    proposal_mass: float | int | Fraction | Decimal = 1.0

    def __post_init__(self) -> None:
        _require_name("segment identifier", self.identifier)
        _require_name("segment source", self.source)
        _require_name("segment target", self.target)
        _require_nonnegative_finite("segment cost", self.cost)
        _require_binary("segment verdict", self.verdict)
        _require_nonnegative_finite("segment proposal mass", self.proposal_mass)

    @property
    def exact_cost(self) -> Fraction:
        return _to_exact_rational(self.cost, "segment cost")

    @property
    def exact_proposal_mass(self) -> Fraction:
        return _to_exact_rational(self.proposal_mass, "segment proposal mass")


@dataclass(frozen=True)
class CompositePath:
    """An admitted composite identified with two declared segment ids."""

    identifier: str
    first_id: str
    second_id: str
    cost: float | int | Fraction | Decimal
    verdict: int
    proposal_mass: float | int | Fraction | Decimal = 1.0

    def __post_init__(self) -> None:
        _require_name("composite identifier", self.identifier)
        _require_name("first segment id", self.first_id)
        _require_name("second segment id", self.second_id)
        _require_nonnegative_finite("composite cost", self.cost)
        _require_binary("composite verdict", self.verdict)
        _require_nonnegative_finite("composite proposal mass", self.proposal_mass)

    @property
    def exact_cost(self) -> Fraction:
        return _to_exact_rational(self.cost, "composite cost")

    @property
    def exact_proposal_mass(self) -> Fraction:
        return _to_exact_rational(self.proposal_mass, "composite proposal mass")


T = TypeVar("T")


def _unique_index(records: Sequence[T], label: str) -> dict[str, T]:
    index: dict[str, T] = {}
    for record in records:
        identifier = getattr(record, "identifier")
        if identifier in index:
            raise PathDataError(f"duplicate {label} identifier: {identifier}")
        index[identifier] = record
    return index


# (boundary state, second-segment id, first-segment id), matching
# Gamma(c,b) x Gamma(b,a) in the paper.
CompatiblePair = tuple[str, str, str]


def _matches_requested_endpoints(
    first: PathSegment,
    second: PathSegment,
    source: str | None,
    target: str | None,
) -> bool:
    """Boundary match, plus the declared kernel endpoints when they are supplied.

    ``first.target == second.source`` is a valid pairing. It is the kernel
    entry ``Z(target | source)`` only when the first segment starts at
    ``source`` and the second segment ends at ``target``.
    """

    if first.target != second.source:
        return False
    if source is not None and first.source != source:
        return False
    if target is not None and second.target != target:
        return False
    return True


def endpoint_group_counts(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
) -> tuple[tuple[str, str, int], ...]:
    """Count compatible pairs by ``(source, target)``, ignoring a later filter."""

    counts: dict[tuple[str, str], int] = {}
    for first in first_segments:
        for second in second_segments:
            if first.target != second.source:
                continue
            key = (first.source, second.target)
            counts[key] = counts.get(key, 0) + 1
    return tuple((src, tgt, counts[(src, tgt)]) for src, tgt in sorted(counts))


def compatible_segment_pairs(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
    source: str | None = None,
    target: str | None = None,
) -> tuple[CompatiblePair, ...]:
    """Return compatible pairs, optionally restricted to one kernel entry.

    With no endpoints, every boundary match is returned. With ``source`` and
    ``target``, the result is the pairing for ``Z(target | source)`` only.
    The picture ``a0 → b → c`` together with ``a1 → b → c`` can be a valid
    pairing and still not be the single entry ``Z(c | a0)``.
    """

    _unique_index(first_segments, "first segment")
    _unique_index(second_segments, "second segment")
    return tuple(
        (first.target, second.identifier, first.identifier)
        for first in first_segments
        for second in second_segments
        if _matches_requested_endpoints(first, second, source, target)
    )


@dataclass(frozen=True)
class BoundaryBijectionReport:
    """Comparison of admitted composites with all compatible segment pairs."""

    expected_pairs: tuple[CompatiblePair, ...]
    observed_pairs: tuple[CompatiblePair, ...]
    issues: tuple[str, ...]

    @property
    def is_bijection(self) -> bool:
        return not self.issues


def boundary_bijection_report(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
    composites: Sequence[CompositePath],
    source: str | None = None,
    target: str | None = None,
) -> BoundaryBijectionReport:
    """Compute G1: composites biject with the compatible pairs for this entry.

    Composites whose segments lie outside the supplied endpoints are not part
    of this bijection. They are omitted here and reported by the kernel audit.
    """

    first_by_id = _unique_index(first_segments, "first segment")
    second_by_id = _unique_index(second_segments, "second segment")
    _unique_index(composites, "composite")
    expected = compatible_segment_pairs(
        first_segments, second_segments, source, target
    )
    observed: list[CompatiblePair] = []
    issues: list[str] = []

    for composite in composites:
        first = first_by_id.get(composite.first_id)
        second = second_by_id.get(composite.second_id)
        if first is None or second is None:
            issues.append(f"G1: {composite.identifier} refers to an unknown segment")
            continue
        if first.target == second.source and not _matches_requested_endpoints(
            first, second, source, target
        ):
            continue
        pair = (first.target, second.identifier, first.identifier)
        observed.append(pair)
        if first.target != second.source:
            issues.append(f"G1: {composite.identifier} joins incompatible segments")

    expected_counts = Counter(expected)
    observed_counts = Counter(observed)
    for pair, count in sorted((expected_counts - observed_counts).items()):
        issues.append(f"G1: compatible pair {pair!r} is missing {count} time(s)")
    for pair, count in sorted((observed_counts - expected_counts).items()):
        issues.append(f"G1: pair {pair!r} is extra or duplicated {count} time(s)")

    return BoundaryBijectionReport(expected, tuple(observed), tuple(issues))


@dataclass(frozen=True)
class KernelCompositionAudit:
    """Computed G1--G4 results and the two sides of the finite kernel identity."""

    g1_bijection: bool
    g2_cost_additive: bool
    g3_evaluator_factorized: bool
    g4_proposal_factorized: bool | None
    composed_value: float
    convolution_value: float
    issues: tuple[str, ...]
    representation: str | None = None
    source: str | None = None
    target: str | None = None
    endpoints_bound: bool = False
    endpoint_groups: tuple[tuple[str, str, int], ...] = ()
    excluded_composite_ids: tuple[str, ...] = ()
    collapsed_positive_weight: bool = False

    @property
    def residual(self) -> float:
        return self.composed_value - self.convolution_value

    @property
    def is_finite(self) -> bool:
        return (
            math.isfinite(self.composed_value)
            and math.isfinite(self.convolution_value)
            and math.isfinite(self.residual)
        )

    @property
    def hypotheses_hold(self) -> bool:
        return (
            self.g1_bijection
            and self.g2_cost_additive
            and self.g3_evaluator_factorized
            and self.g4_proposal_factorized is not False
        )

    @property
    def structural_status(self) -> str:
        """G1--G4 on the audited entry, separate from the float comparison."""

        if self.hypotheses_hold:
            return EXACT_HYPOTHESES_HOLD
        return HYPOTHESES_FAILED

    @property
    def numerical_status(self) -> str:
        """Float-comparison status. It is not a proof that the kernel identity holds.

        ``EXACT_HYPOTHESES_HOLD`` is ``structural_status``, not this value.
        """

        if self.representation is not None:
            return self.representation
        if math.isinf(self.composed_value) or math.isinf(self.convolution_value):
            return NUMERICAL_OVERFLOW
        if not self.is_finite:
            return NUMERICAL_UNRESOLVED
        if _floats_agree_without_collapsed_zero(self.composed_value, self.convolution_value):
            return NUMERICAL_AGREEMENT
        return NUMERICAL_DISAGREEMENT

    @property
    def identity_holds(self) -> bool:
        """Numerical agreement only. Underflow to float zero is not agreement."""

        return self.numerical_status == NUMERICAL_AGREEMENT


def _floats_agree_without_collapsed_zero(left: float, right: float) -> bool:
    """Compare finite kernel values without treating a collapsed zero as close.

    ``math.isclose(0.0, 1e-15, rel_tol=1e-12, abs_tol=1e-12)`` is true. That
    comparison is not kernel agreement: a zero agrees only with a zero, and
    only when the caller has not already classified a positive weight as
    collapsed.
    """

    if not math.isfinite(left) or not math.isfinite(right):
        return False
    if left == 0.0 or right == 0.0:
        return left == 0.0 and right == 0.0
    return math.isclose(
        left,
        right,
        rel_tol=_NUMERICAL_RELATIVE_TOLERANCE,
        abs_tol=_NUMERICAL_ABSOLUTE_TOLERANCE,
    )


def _is_exact_zero_number(value: int | float | Fraction | Decimal) -> bool:
    if isinstance(value, float):
        return value == 0.0
    return value == 0


def _kernel_term(
    verdict: int,
    cost: int | float | Fraction | Decimal,
    proposal_mass: int | float | Fraction | Decimal,
    decay: float,
    weighted: bool,
) -> tuple[float, float | None]:
    """Return the float weight and its log, without promoting float zero to exact zero.

    ``None`` means the mathematical weight is exactly zero. ``-inf`` means a
    positive weight left the float range. The float value is still returned
    for the legacy sum; it is not an exact substitute for the log.
    """

    if verdict == 0:
        return 0.0, None
    if weighted and _is_exact_zero_number(proposal_mass):
        return 0.0, None
    mass = float(proposal_mass) if weighted else 1.0
    if weighted and mass == 0.0:
        return 0.0, float("-inf")
    scaled = float(decay) * float(cost)
    if not math.isfinite(scaled):
        return 0.0, float("-inf")
    return mass * math.exp(-scaled), math.log(mass) - scaled


def _positive_term_status(weight: float, log_weight: float) -> str:
    """Classify a term whose mathematical weight is not exactly zero.

    A float image of 0 is underflow, including ``math.exp(-1000) == 0.0`` and
    ``math.exp(-500) ** 2 == 0.0``. An infinite float image is overflow. This
    does not call ``math.exp`` on the stored log: a large positive log raises
    ``OverflowError`` and is already visible as an infinite weight.
    """

    if log_weight == float("-inf") or weight == 0.0:
        return NUMERICAL_UNDERFLOW
    if math.isinf(weight):
        return NUMERICAL_OVERFLOW
    return "REPRESENTABLE"


def _product_term(
    left: tuple[float, float | None], right: tuple[float, float | None]
) -> tuple[float, float | None]:
    left_weight, left_log = left
    right_weight, right_log = right
    if left_log is None or right_log is None:
        return 0.0, None
    return left_weight * right_weight, left_log + right_log


def _side_representation(
    terms: Sequence[tuple[float, float | None]],
) -> tuple[float, str]:
    weights = [weight for weight, _log_weight in terms]
    statuses = [
        _positive_term_status(weight, log_weight)
        for weight, log_weight in terms
        if log_weight is not None
    ]
    total = sum(weights)
    # A sum of finite values can still overflow, as with two masses of 1e308.
    if NUMERICAL_OVERFLOW in statuses or math.isinf(total):
        return total, NUMERICAL_OVERFLOW
    if NUMERICAL_UNDERFLOW in statuses:
        return total, NUMERICAL_UNDERFLOW
    return total, "REPRESENTABLE"


def _outside_requested_entry(
    first: PathSegment,
    second: PathSegment,
    source: str | None,
    target: str | None,
) -> bool:
    return first.target == second.source and not _matches_requested_endpoints(
        first, second, source, target
    )


def audit_kernel_composition(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
    composites: Sequence[CompositePath],
    *,
    decay: float,
    proposal_weighted: bool = False,
    source: str | None = None,
    target: str | None = None,
) -> KernelCompositionAudit:
    """Evaluate one finite kernel entry and separate structure from float status.

    ``source`` and ``target`` bind ``Z(target | source)``. Omitting them sums
    every compatible endpoint pair; that sum is not automatically one entry.
    Log-domain weights detect collapse. They do not replace the composition
    theorem or turn a float zero into an exact zero.
    """

    _require_nonnegative_finite("decay", decay)
    first = tuple(first_segments)
    second = tuple(second_segments)
    joined = tuple(composites)
    report = boundary_bijection_report(first, second, joined, source, target)
    first_by_id = _unique_index(first, "first segment")
    second_by_id = _unique_index(second, "second segment")
    issues = list(report.issues)
    valid_references = True
    excluded: list[str] = []
    composed_terms: list[tuple[float, float | None]] = []

    for composite in joined:
        left = first_by_id.get(composite.first_id)
        right = second_by_id.get(composite.second_id)
        if left is not None and right is not None and _outside_requested_entry(
            left, right, source, target
        ):
            excluded.append(composite.identifier)
            continue
        if left is None or right is None:
            valid_references = False
            composed_terms.append(
                _kernel_term(
                    composite.verdict,
                    composite.cost,
                    composite.proposal_mass,
                    float(decay),
                    proposal_weighted,
                )
            )
            continue
        if composite.exact_cost != left.exact_cost + right.exact_cost:
            issues.append(f"G2: cost is not additive for {composite.identifier}")
        if composite.verdict != left.verdict * right.verdict:
            issues.append(f"G3: verdict does not factor for {composite.identifier}")
        if (
            proposal_weighted
            and composite.exact_proposal_mass
            != left.exact_proposal_mass * right.exact_proposal_mass
        ):
            issues.append(
                f"G4: proposal mass does not factor for {composite.identifier}"
            )
        composed_terms.append(
            _kernel_term(
                composite.verdict,
                composite.cost,
                composite.proposal_mass,
                float(decay),
                proposal_weighted,
            )
        )

    convolution_terms = [
        _product_term(
            _kernel_term(
                left.verdict, left.cost, left.proposal_mass, float(decay), proposal_weighted
            ),
            _kernel_term(
                right.verdict,
                right.cost,
                right.proposal_mass,
                float(decay),
                proposal_weighted,
            ),
        )
        for left in first
        for right in second
        if _matches_requested_endpoints(left, right, source, target)
    ]
    composed_value, composed_status = _side_representation(composed_terms)
    convolution_value, convolution_status = _side_representation(convolution_terms)
    if composed_status == NUMERICAL_OVERFLOW or convolution_status == NUMERICAL_OVERFLOW:
        representation = NUMERICAL_OVERFLOW
    elif composed_status == NUMERICAL_UNDERFLOW or convolution_status == NUMERICAL_UNDERFLOW:
        representation = NUMERICAL_UNDERFLOW
    elif _floats_agree_without_collapsed_zero(composed_value, convolution_value):
        representation = NUMERICAL_AGREEMENT
    else:
        representation = NUMERICAL_DISAGREEMENT
    g2 = valid_references and not any(issue.startswith("G2:") for issue in issues)
    g3 = valid_references and not any(issue.startswith("G3:") for issue in issues)
    g4 = (
        valid_references and not any(issue.startswith("G4:") for issue in issues)
        if proposal_weighted
        else None
    )
    return KernelCompositionAudit(
        report.is_bijection,
        g2,
        g3,
        g4,
        composed_value,
        convolution_value,
        tuple(issues),
        representation,
        source,
        target,
        source is not None and target is not None,
        endpoint_group_counts(first, second),
        tuple(excluded),
        representation == NUMERICAL_UNDERFLOW,
    )


def assert_kernel_composition(
    *args: object, **kwargs: object
) -> KernelCompositionAudit:
    """Return a clean audit or explain which data-derived hypothesis failed."""

    audit = audit_kernel_composition(*args, **kwargs)  # type: ignore[arg-type]
    if not audit.hypotheses_hold:
        raise CompositionHypothesisError("; ".join(audit.issues))
    if audit.numerical_status == NUMERICAL_UNDERFLOW:
        raise NumericalRefusalError(
            "numerical representation failed (NUMERICAL_UNDERFLOW): "
            "a nonzero mathematical weight collapsed; "
            "a float zero is not an exact mathematical zero; "
            f"composed={audit.composed_value!r}, convolution={audit.convolution_value!r}, "
            f"residual={audit.residual!r}"
        )
    if audit.numerical_status in (NUMERICAL_OVERFLOW, NUMERICAL_UNRESOLVED):
        raise NumericalRefusalError(
            f"numerical representation failed ({audit.numerical_status}): "
            f"composed={audit.composed_value!r}, convolution={audit.convolution_value!r}, "
            f"residual={audit.residual!r}"
        )
    if not audit.identity_holds:
        raise InvariantViolationError(
            f"kernel identity failed with residual {audit.residual!r}"
        )
    return audit


def integer_boundary_products(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
) -> list[int]:
    """Flatten each boundary into left-weight times right-weight."""

    products: list[int] = []
    for left, right in groups:
        for scale in left:
            products.extend(scale * weight for weight in right)
    return products


def integer_group_convolution(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
) -> int:
    """Sum over boundaries of left-sum times right-sum."""

    return sum(sum(left) * sum(right) for left, right in groups)


def integer_kernel_residual_is_zero(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
    composite: Sequence[int],
) -> bool:
    """Return whether flattened integer boundary products have residual zero."""

    expected = integer_boundary_products(groups)
    if list(composite) != expected:
        raise ValueError("composite weights are not the flattened boundary products")
    return sum(composite) - integer_group_convolution(groups) == 0


U = TypeVar("U")


@dataclass(frozen=True)
class QuotientClassViolation:
    """One computed class on which the evaluator is not constant."""

    class_id: Hashable
    member_indices: tuple[int, ...]
    verdicts: tuple[int, ...]


def _evaluated_classes(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> dict[Hashable, list[tuple[int, int]]]:
    classes: dict[Hashable, list[tuple[int, int]]] = {}
    for index, element in enumerate(elements):
        class_id = class_of(element)
        try:
            hash(class_id)
        except TypeError as error:
            raise TypeError("quotient class identifiers must be hashable") from error
        verdict = evaluate(element)
        _require_binary(f"evaluator output at index {index}", verdict)
        classes.setdefault(class_id, []).append((index, verdict))
    return classes


def quotient_class_violations(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> tuple[QuotientClassViolation, ...]:
    """Compute all equivalence classes and report exactly the mixed ones."""

    violations = []
    for class_id, members in _evaluated_classes(elements, class_of, evaluate).items():
        verdicts = tuple(verdict for _, verdict in members)
        if len(set(verdicts)) > 1:
            violations.append(
                QuotientClassViolation(
                    class_id,
                    tuple(index for index, _ in members),
                    verdicts,
                )
            )
    return tuple(violations)


def descend_evaluator(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> Mapping[Hashable, int]:
    """Construct the quotient evaluator on the classes realized by ``elements``.

    An evaluator E descends through q: X -> X/~ to \\bar{E} with
    E = \\bar{E} \\circ q on the supplied elements exactly when E is constant on
    each realized class. The returned map does not recover a class or a carrier
    element outside that supplied domain. Uniqueness on the whole quotient is
    the prose theorem; this function only builds the realized classes.
    """

    classes = _evaluated_classes(elements, class_of, evaluate)
    mixed = [
        class_id
        for class_id, members in classes.items()
        if len({verdict for _, verdict in members}) > 1
    ]
    if mixed:
        raise QuotientDescentError(f"evaluator varies in quotient classes {mixed!r}")
    return {class_id: members[0][1] for class_id, members in classes.items()}


ROLE_NAMES = (
    "finite obstruction",
    "foundations",
    "representation",
    "observer",
    "continuum shadow",
    "action and alignment",
)


@dataclass(frozen=True)
class RoleOverlay:
    """The common verdict record plus role context that is not theorem evidence.

    ``context_status`` is ``descriptive`` or ``schema_validated``. Neither
    status is evidence-backed. PL-025-9 still applies: declared pairs, including
    ``(("scope", "declared"),)``, are not trace-level evidence.
    """

    role: str
    verdict: EvaluatorVerdictTriple
    context: tuple[tuple[str, str], ...]
    context_status: str = CONTEXT_DESCRIPTIVE

    def __post_init__(self) -> None:
        if self.role not in ROLE_NAMES:
            raise ValueError(f"unknown role: {self.role!r}")
        if not self.context or any(not key or not value for key, value in self.context):
            raise ValueError("role context must contain nonempty key/value pairs")
        if self.context_status not in (CONTEXT_DESCRIPTIVE, CONTEXT_SCHEMA_VALIDATED):
            raise ValueError(f"unknown context status: {self.context_status!r}")

    @property
    def evidence_backed(self) -> bool:
        """Role context is never theorem evidence, whatever its status field says."""

        return False


def observer_score(weight: int, residual: int) -> int:
    """The declared observation-envelope score ``S_w(R) = wR``."""

    return weight * residual


def fixed_verdicts_preserve_defect(
    before: EvaluatorVerdictTriple, after: EvaluatorVerdictTriple
) -> bool:
    """Return whether equal verdict triples preserve the defect.

    Equal triples are not equal observations. The carrier, evaluator, demand,
    observation interval, transport, and underlying trace may all differ.
    """

    if before != after:
        raise ObservationChangedError("the pre/post verdict triples are not fixed")
    return before.evaluator_defect == after.evaluator_defect


def fixed_observation_preserves_defect(
    before: EvaluatorVerdictTriple, after: EvaluatorVerdictTriple
) -> bool:
    """Alias of ``fixed_verdicts_preserve_defect``.

    The historical name does not mean the observations are the same.
    """

    return fixed_verdicts_preserve_defect(before, after)


def defect_commutes_with_transport(
    domain: Sequence[object],
    transport: Callable[[object], object],
    e1_x: Callable[[object], int],
    e2_x: Callable[[object], int],
    eg_x: Callable[[object], int],
    e1_y: Callable[[object], int],
    e2_y: Callable[[object], int],
    eg_y: Callable[[object], int],
) -> bool:
    """Check that evaluators commuting with ``f`` transport ``Delta_E`` on ``domain``.

    The check uses only the supplied carrier. It does not recover values off
    that domain. If any evaluator fails to commute with ``transport``, this
    raises ``ObservationChangedError`` instead of reporting preservation.
    """

    if not domain:
        raise ValueError("transport check requires a nonempty supplied domain")
    evaluators_x = (e1_x, e2_x, eg_x)
    evaluators_y = (e1_y, e2_y, eg_y)
    for item in domain:
        image = transport(item)
        for index, (evaluate_x, evaluate_y) in enumerate(zip(evaluators_x, evaluators_y)):
            left_value = evaluate_x(item)
            right_value = evaluate_y(image)
            _require_binary(f"evaluator {index} on the supplied domain", left_value)
            _require_binary(f"evaluator {index} on the transported point", right_value)
            if left_value != right_value:
                raise ObservationChangedError(
                    "an evaluator does not commute with the supplied transport"
                )
    return True


def require_non_collapsing(outputs: Iterable[int]) -> bool:
    """Reject empty, singleton, or constant finite output samples.

    Passing this check is deliberately not a task-specific adequacy proof.
    """

    sample = tuple(outputs)
    for index, value in enumerate(sample):
        _require_binary(f"evaluator output at index {index}", value)
    if len(sample) < 2 or len(set(sample)) < 2:
        raise DetectorAdequacyError(
            "the observed outputs do not witness a nonconstant evaluator"
        )
    return True
