"""Thymic negative selection: screen a detector rule against a self panel.

A candidate rule is run over every fixture of a panel of known-clean inputs
(code, proofs, prompts, candidate documents). A rule that matches any of them
is refused ("apoptosis"): it would fire on healthy input.

The screen runs the predicate that will execute. When the caller passes the
matcher that will run the rule, the thymus calls that matcher on each fixture,
so a rule whose matcher ignores `match_pattern` cannot pass by having an
innocuous pattern. Without a matcher, only rules bound to the regex matcher can
be screened (with the same bounded regex subset the regex matcher uses); any
other rule is refused as `THYMUS_MATCHER_UNBOUND`. A rule bound to a different
matcher than the one supplied is refused as `MATCHER_BINDING_MISMATCH`.

Passing the panel shows only that the rule did not fire on these fixtures; it
is not a proof of zero false positives in general.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import Sequence

from .normalize import NORMALIZER_VERSION_HASH, normalize_python
from .ports import AntigenMatcher, MatcherBindingRefusal, bound_rules
from .safe_pattern import UnsafePatternRefusal, compile_safe_pattern
from .value_objects import REGEX_MATCHER_ID, DetectorRule, Signal1Match


@dataclass(frozen=True, slots=True)
class ThymusSelectionResult:
    """Exact-type result from Thymic Central Tolerance evaluation."""
    rule_id: str
    is_admitted: bool
    self_fixtures_tested: int
    autoimmune_violations: int
    first_violating_sample: str | None
    rationale: str
    matcher_id: str = "raw_regex"
    normalizer_version_hash: str = "identity"

    def __post_init__(self) -> None:
        if not isinstance(self.rule_id, str) or not self.rule_id.strip():
            raise ValueError("rule_id must be non-empty string")
        if not isinstance(self.is_admitted, bool):
            raise TypeError("is_admitted must be a boolean")
        if not isinstance(self.self_fixtures_tested, int) or self.self_fixtures_tested < 0:
            raise ValueError("self_fixtures_tested must be non-negative int")
        if not isinstance(self.autoimmune_violations, int) or self.autoimmune_violations < 0:
            raise ValueError("autoimmune_violations must be non-negative int")
        if self.first_violating_sample is not None and not isinstance(self.first_violating_sample, str):
            raise TypeError("first_violating_sample must be string or None")
        if not isinstance(self.rationale, str) or not self.rationale.strip():
            raise ValueError("rationale must be non-empty string")
        if not isinstance(self.matcher_id, str) or not self.matcher_id.strip():
            raise ValueError("matcher_id must be non-empty string")
        if not isinstance(self.normalizer_version_hash, str) or not self.normalizer_version_hash.strip():
            raise ValueError("normalizer_version_hash must be non-empty string")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.rule_id == other.rule_id
            and self.is_admitted is other.is_admitted
            and self.self_fixtures_tested == other.self_fixtures_tested
            and self.autoimmune_violations == other.autoimmune_violations
            and self.first_violating_sample == other.first_violating_sample
            and self.rationale == other.rationale
            and self.matcher_id == other.matcher_id
            and self.normalizer_version_hash == other.normalizer_version_hash
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.rule_id,
            self.is_admitted,
            self.self_fixtures_tested,
            self.autoimmune_violations,
            self.first_violating_sample,
            self.rationale,
            self.matcher_id,
            self.normalizer_version_hash,
        ))


class NormalizedMatcher:
    """AntigenMatcher implementing value-preserving normalization before pattern evaluation.

    Satisfies the `AntigenMatcher` protocol. Normalizes candidate content (BOM, CRLF,
    markdown fences, trailing whitespace) before pattern matching so superficial
    variations do not cause false-positive matches on clean reference fixtures.
    """

    matcher_id: str
    detector_predicates: frozenset[str]
    reports_content_offsets: bool
    normalizer_version_hash: str

    def __init__(
        self,
        matcher_id: str = "normalized_matcher",
        detector_predicates: frozenset[str] = frozenset(),
        reports_content_offsets: bool = False,
        normalizer_version_hash: str = NORMALIZER_VERSION_HASH,
    ) -> None:
        self.matcher_id = matcher_id
        self.detector_predicates = detector_predicates
        self.reports_content_offsets = reports_content_offsets
        self.normalizer_version_hash = normalizer_version_hash

    def normalize(self, content: str) -> str:
        """Apply value-preserving normalization."""
        return normalize_python(content).text

    def match_antigen(
        self, content: str, rules: Sequence[DetectorRule]
    ) -> Sequence[Signal1Match]:
        """Scan candidate content against active rules after value-preserving normalization."""
        active = bound_rules(self.matcher_id, rules)
        if not active:
            return ()

        normalized_text = self.normalize(content)
        matches: list[Signal1Match] = []
        for rule in active:
            try:
                rx = compile_safe_pattern(rule.match_pattern)
                m = rx.search(normalized_text)
                if m is not None:
                    matches.append(
                        Signal1Match(
                            epitope_name=rule.target_epitope,
                            pattern_matched=m.group(0),
                            confidence=rule.affinity_score,
                            offset=m.start() if self.reports_content_offsets else 0,
                            detector_id=rule.rule_id,
                            matched_locus=rule.match_pattern,
                            match_signature=rule.rule_id,
                        )
                    )
            except (UnsafePatternRefusal, re.error):
                continue

        return tuple(matches)


@dataclass(frozen=True)
class CandidateDetector:
    """Candidate detector submitted for thymic central tolerance screening."""
    pattern: str
    is_admitted: bool = False
    rule_id: str = "candidate_rule"
    self_tolerant: bool = False


@dataclass(frozen=True)
class CandidateEvaluationResult:
    """Result of thymic negative selection on candidate detector."""
    self_tolerant: bool
    is_admitted: bool = False
    evaluation_error: str | None = None


class ThymusPanelRefusal(ValueError):
    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


class ThymusGate:
    """Central tolerance filter rejecting detectors that cross-react with self-fixtures."""

    def __init__(
        self,
        self_panel: Sequence[str] | None = None,
        self_panel_id: str | None = None,
    ) -> None:
        if self_panel is None:
            if self_panel_id is not None:
                raise ThymusPanelRefusal("SELF_PANEL_UNRESOLVED", self_panel_id)
            raise ThymusPanelRefusal("SELF_PANEL_REQUIRED", "provide clean reference fixtures")
        self._self_panel = tuple(self_panel)
        if not self._self_panel:
            raise ThymusPanelRefusal("SELF_PANEL_EMPTY", "self_panel must contain at least one clean reference fixture")
        self.self_panel_id = self_panel_id

    def evaluate_candidate(self, candidate: CandidateDetector) -> CandidateEvaluationResult:
        """Screen candidate against self panel; fails closed on invalid pattern or unresolvable panel."""
        import re
        try:
            rx = re.compile(candidate.pattern)
            matched = any(rx.search(f) for f in self._self_panel)
            return CandidateEvaluationResult(
                self_tolerant=not matched,
                is_admitted=False,
            )
        except Exception as exc:
            return CandidateEvaluationResult(
                self_tolerant=False,
                is_admitted=False,
                evaluation_error=f"{type(exc).__name__}: {exc}",
            )

    @property
    def fixture_count(self) -> int:
        return len(self._self_panel)

    def _refused(
        self,
        rule: DetectorRule,
        rationale: str,
        matcher_id: str = "raw_regex",
        normalizer_version_hash: str = "identity",
    ) -> ThymusSelectionResult:
        return ThymusSelectionResult(
            rule_id=rule.rule_id,
            is_admitted=False,
            self_fixtures_tested=0,
            autoimmune_violations=0,
            first_violating_sample=None,
            rationale=rationale,
            matcher_id=matcher_id,
            normalizer_version_hash=normalizer_version_hash,
        )

    def evaluate_rule(
        self, rule: DetectorRule, matcher: AntigenMatcher | None = None
    ) -> ThymusSelectionResult:
        """Run the rule's own predicate over every self fixture."""
        if type(rule) is not DetectorRule:
            raise TypeError("rule must be an exact DetectorRule")
        # Screen the rule as if active: an inactive rule is skipped by every
        # matcher and would otherwise pass the panel vacuously.
        probe = replace(rule, is_active=True)
        active_matcher_id = getattr(matcher, "matcher_id", rule.matcher_id)
        norm_hash = getattr(matcher, "normalizer_version_hash", "identity")
        if matcher is not None:
            if active_matcher_id != rule.matcher_id:
                return self._refused(
                    rule,
                    f"MATCHER_BINDING_MISMATCH: rule {rule.rule_id} is bound to "
                    f"{rule.matcher_id!r}, but the screening matcher is {active_matcher_id!r}",
                    matcher_id=active_matcher_id,
                    normalizer_version_hash=norm_hash,
                )

            def fires(fixture: str) -> bool:
                return bool(matcher.match_antigen(fixture, (probe,)))
        elif rule.matcher_id == REGEX_MATCHER_ID:
            try:
                pattern = compile_safe_pattern(rule.match_pattern)
            except UnsafePatternRefusal as err:
                return self._refused(
                    rule,
                    f"Refused pattern ({err.code}): {err.detail}",
                    matcher_id=rule.matcher_id,
                    normalizer_version_hash="identity",
                )

            def fires(fixture: str) -> bool:
                return pattern.search(fixture) is not None
        else:
            return self._refused(
                rule,
                f"THYMUS_MATCHER_UNBOUND: rule {rule.rule_id} runs on matcher "
                f"{rule.matcher_id!r}; screening it needs that matcher",
                matcher_id=rule.matcher_id,
                normalizer_version_hash="identity",
            )

        violations = 0
        first_violation: str | None = None
        for fixture in self._self_panel:
            try:
                hit = fires(fixture)
            except (UnsafePatternRefusal, MatcherBindingRefusal) as err:
                return self._refused(
                    rule,
                    f"Refused rule ({err.code}): {err.detail}",
                    matcher_id=active_matcher_id,
                    normalizer_version_hash=norm_hash,
                )
            if hit:
                violations += 1
                if first_violation is None:
                    first_violation = fixture[:120]

        if violations > 0:
            return ThymusSelectionResult(
                rule_id=rule.rule_id,
                is_admitted=False,
                self_fixtures_tested=len(self._self_panel),
                autoimmune_violations=violations,
                first_violating_sample=first_violation,
                rationale=(
                    f"Autoimmune apoptosis: candidate detector {rule.rule_id} triggered on {violations} "
                    f"healthy self fixture(s) out of {len(self._self_panel)}. Purged."
                ),
                matcher_id=active_matcher_id,
                normalizer_version_hash=norm_hash,
            )

        return ThymusSelectionResult(
            rule_id=rule.rule_id,
            is_admitted=True,
            self_fixtures_tested=len(self._self_panel),
            autoimmune_violations=0,
            first_violating_sample=None,
            rationale=(
                f"Self-tolerance certified: candidate detector {rule.rule_id} (matcher "
                f"{rule.matcher_id}) matched none of the {len(self._self_panel)} self fixtures. "
                "This is evidence about these fixtures only."
            ),
            matcher_id=active_matcher_id,
            normalizer_version_hash=norm_hash,
        )
