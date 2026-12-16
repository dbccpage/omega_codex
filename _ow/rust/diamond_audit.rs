// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__diamond_audit.rs bytes=19505 sha256=e9cc61c57d98ff8b9e62cffb6257b4a8582813afe344220c73c08bcad6544fca
// --- yaml
// title: diamond_audit
// file_name: omega_engine_diamond_audit.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_diamond_audit.rs
// status: Diamond
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Ω)
// substrate: Rust
// lambda: L108
// tower_address: ascent/lambdas/l108/diamond_audit.rs
// ---

//! # Diamond Auditor — Post-Woland Audit Engine
//!
//! Rust replacement for `application/services/diamond_audit.py`.
//!
//! Audits compressed code for invariant conservation. Produces a recommendation:
//! - `Commit`: quality >= threshold
//! - `Iterate`: quality below threshold but iterations remain
//! - `Abort`: quality < 0.3
//!
//! Also includes the Diamond Press scoring core (extracted from diamond_press.py
//! `_run_audit()`) — pure deterministic scoring without LLM dependencies.

use serde::{Deserialize, Serialize};
use std::collections::HashSet;

// ============================================================================
// Types
// ============================================================================

/// Audit recommendation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AuditRecommendation {
    /// Quality >= threshold — commit the code.
    Commit,
    /// Quality below threshold, iterations remain — iterate.
    Iterate,
    /// Quality < 0.3 — abort the pipeline.
    Abort,
}

impl std::fmt::Display for AuditRecommendation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Commit => write!(f, "commit"),
            Self::Iterate => write!(f, "iterate"),
            Self::Abort => write!(f, "abort"),
        }
    }
}

/// A single invariant conservation check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvariantCheck {
    /// Name of the invariant being checked.
    pub invariant_name: String,
    /// Whether the invariant is conserved.
    pub conserved: bool,
    /// Evidence for the check result.
    pub evidence: String,
}

/// Complete result from a symmetry audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymmetryAuditResult {
    /// Quality score in [0.0, 1.0].
    pub quality_score: f64,
    /// Individual invariant checks.
    pub invariants: Vec<InvariantCheck>,
    /// Identified gaps in the magic/logic.
    pub magic_gaps: Vec<String>,
    /// Detected anomalies.
    pub anomalies: Vec<String>,
    /// Whether the audit passed.
    pub passed: bool,
    /// Recommendation: commit, iterate, or abort.
    pub recommendation: AuditRecommendation,
}

/// Result from the Diamond Press candidate scoring.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CandidateScore {
    /// Overall quality score in [0.0, 1.0].
    pub score: f64,
    /// Issues found during scoring.
    pub issues: Vec<String>,
    /// Recommendation based on score.
    pub recommendation: AuditRecommendation,
    /// Whether the code is parseable.
    pub parseable: bool,
    /// Code length in characters.
    pub code_length: usize,
    /// Number of import statements.
    pub import_count: usize,
    /// Whether the code has function/class definitions.
    pub has_definitions: bool,
}

// ============================================================================
// Diamond Auditor
// ============================================================================

/// Audits compressed code for invariant conservation.
pub struct DiamondAuditor {
    /// Quality threshold for "commit" recommendation.
    pub quality_threshold: f64,
}

impl DiamondAuditor {
    pub fn new(quality_threshold: f64) -> Self {
        Self { quality_threshold }
    }

    /// Determine recommendation based on quality score and iteration state.
    pub fn determine_recommendation(
        &self,
        quality_score: f64,
        iteration: u32,
        max_iterations: u32,
    ) -> AuditRecommendation {
        if quality_score >= self.quality_threshold {
            AuditRecommendation::Commit
        } else if quality_score < 0.3 {
            AuditRecommendation::Abort
        } else if iteration >= max_iterations {
            AuditRecommendation::Commit // Best effort at max iterations
        } else {
            AuditRecommendation::Iterate
        }
    }

    /// Build a SymmetryAuditResult from raw agent output.
    pub fn build_result(
        &self,
        raw_quality: f64,
        raw_invariants: Vec<InvariantCheck>,
        magic_gaps: Vec<String>,
        anomalies: Vec<String>,
        iteration: u32,
        max_iterations: u32,
    ) -> SymmetryAuditResult {
        let quality_score = raw_quality.clamp(0.0, 1.0);
        let recommendation =
            self.determine_recommendation(quality_score, iteration, max_iterations);
        let passed = quality_score >= self.quality_threshold;

        SymmetryAuditResult {
            quality_score,
            invariants: raw_invariants,
            magic_gaps,
            anomalies,
            passed,
            recommendation,
        }
    }
}

impl Default for DiamondAuditor {
    fn default() -> Self {
        Self::new(0.8)
    }
}

// ============================================================================
// Diamond Press Candidate Scorer
// ============================================================================

/// Pure deterministic scoring engine for Diamond Press candidates.
///
/// Extracted from `diamond_press.py::_run_audit()`.
/// No LLM dependencies — pure code analysis.
pub struct CandidateScorer {
    pub quality_threshold: f64,
}

impl CandidateScorer {
    pub fn new(quality_threshold: f64) -> Self {
        Self { quality_threshold }
    }

    /// Score a code candidate.
    ///
    /// Scoring criteria:
    /// 1. Parsability: valid Python syntax? (+0.5)
    /// 2. Code length: 500+ chars = +0.15, 2000+ = +0.2
    /// 3. Import count: 3+ = +0.1, 1+ = +0.05
    /// 4. Has function/class definitions: +0.1
    /// 5. Koroviev severity penalty: critical = -0.15, major = -0.05
    pub fn score(&self, code: &str, jester_output: Option<&str>) -> CandidateScore {
        let mut score: f64 = 0.0;
        let mut issues: Vec<String> = Vec::new();

        // 1. Parsability check (biggest signal)
        // We check for obvious Python syntax issues heuristically
        let parseable = self.check_parseable(code);
        if parseable {
            score += 0.5;
        } else {
            issues.push("Code appears to have syntax errors".to_string());
        }

        // 2. Code length scoring
        let code_len = code.trim().len();
        if code_len > 2000 {
            score += 0.2;
        } else if code_len > 500 {
            score += 0.15;
        } else if code_len > 100 {
            score += 0.1;
        } else {
            issues.push(format!("Very short code: {} chars", code_len));
        }

        // 3. Import count
        let import_count = code.matches("import ").count();
        if import_count >= 3 {
            score += 0.1;
        } else if import_count >= 1 {
            score += 0.05;
        } else {
            issues.push("No imports found".to_string());
        }

        // 4. Has function/class definitions
        let has_def = code.contains("def ") || code.contains("class ");
        if has_def {
            score += 0.1;
        } else {
            issues.push("No function or class definitions".to_string());
        }

        // 5. Koroviev severity penalty
        if let Some(jester) = jester_output {
            let jester_lower = jester.to_lowercase();
            if jester_lower.contains("\"critical\"") {
                score -= 0.15;
                issues.push("Jester flagged CRITICAL severity".to_string());
            } else if jester_lower.contains("\"major\"") {
                score -= 0.05;
                issues.push("Jester flagged MAJOR severity".to_string());
            }
        }

        // Clamp to [0, 1]
        score = score.clamp(0.0, 1.0);

        let recommendation = if score >= self.quality_threshold {
            AuditRecommendation::Commit
        } else if score < 0.3 {
            AuditRecommendation::Abort
        } else {
            AuditRecommendation::Iterate
        };

        CandidateScore {
            score,
            issues,
            recommendation,
            parseable,
            code_length: code_len,
            import_count,
            has_definitions: has_def,
        }
    }

    /// Heuristic Python parsability check.
    ///
    /// Checks for common syntax issues without a full parser.
    fn check_parseable(&self, code: &str) -> bool {
        let code = code.trim();
        if code.is_empty() {
            return false;
        }

        // Check balanced parentheses, brackets, braces
        let mut paren_depth: i32 = 0;
        let mut bracket_depth: i32 = 0;
        let mut brace_depth: i32 = 0;
        let mut in_string = false;
        let mut string_char = '"';

        for ch in code.chars() {
            if in_string {
                if ch == string_char {
                    in_string = false;
                }
                continue;
            }
            match ch {
                '"' | '\'' => {
                    in_string = true;
                    string_char = ch;
                }
                '(' => paren_depth += 1,
                ')' => paren_depth -= 1,
                '[' => bracket_depth += 1,
                ']' => bracket_depth -= 1,
                '{' => brace_depth += 1,
                '}' => brace_depth -= 1,
                _ => {}
            }
            if paren_depth < 0 || bracket_depth < 0 || brace_depth < 0 {
                return false;
            }
        }

        paren_depth == 0 && bracket_depth == 0 && brace_depth == 0
    }
}

impl Default for CandidateScorer {
    fn default() -> Self {
        Self::new(0.8)
    }
}

// ============================================================================
// Trap Detection (extracted from diamond_press.py deterministic trap logic)
// ============================================================================

/// Deterministic trap detectors for the Diamond Press pipeline.
///
/// Detects:
/// - **ElegantNonsense**: Beauty > Substance — code that looks good but does nothing
/// - **ConceptualAttractorLoop**: Code converging to the same abstract pattern
pub struct TrapDetectors;

impl TrapDetectors {
    /// Check for Elegant Nonsense: code that uses fancy patterns
    /// but has low substance (many abstract class defs, few concrete implementations).
    pub fn check_elegant_nonsense(code: &str) -> bool {
        let abstract_markers: HashSet<&str> = [
            "metaclass=",
            "ABC",
            "abstractmethod",
            "Protocol",
            "TypeVar",
            "Generic[",
            "NotImplementedError",
        ]
        .into_iter()
        .collect();

        let mut abstract_count = 0;
        let mut concrete_count = 0;

        for line in code.lines() {
            let trimmed = line.trim();
            if abstract_markers.iter().any(|m| trimmed.contains(m)) {
                abstract_count += 1;
            }
            if trimmed.starts_with("return ") && !trimmed.contains("NotImplementedError") {
                concrete_count += 1;
            }
        }

        // If abstract markers dominate (> 3x concrete returns), it's elegant nonsense
        abstract_count > 3 && concrete_count > 0 && abstract_count > concrete_count * 3
    }

    /// Check for Conceptual Attractor Loop: current code is suspiciously
    /// similar to a previous iteration (same structure, different variable names).
    pub fn check_conceptual_attractor_loop(current: &str, previous: &str) -> bool {
        if current.is_empty() || previous.is_empty() {
            return false;
        }

        // Normalize both: remove whitespace variations, lowercase
        let normalize = |s: &str| -> String {
            s.lines()
                .map(|l| l.trim())
                .filter(|l| !l.is_empty() && !l.starts_with('#'))
                .collect::<Vec<_>>()
                .join("\n")
                .to_lowercase()
        };

        let norm_current = normalize(current);
        let norm_previous = normalize(previous);

        if norm_current.is_empty() || norm_previous.is_empty() {
            return false;
        }

        // Simple similarity: shared lines / max lines
        let current_lines: HashSet<&str> = norm_current.lines().collect();
        let previous_lines: HashSet<&str> = norm_previous.lines().collect();
        let shared = current_lines.intersection(&previous_lines).count();
        let max_lines = current_lines.len().max(previous_lines.len());

        if max_lines == 0 {
            return false;
        }

        let similarity = shared as f64 / max_lines as f64;
        // > 80% line overlap suggests attractor loop
        similarity > 0.8
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // DiamondAuditor tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_recommendation_commit() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.85, 1, 3),
            AuditRecommendation::Commit
        );
    }

    #[test]
    fn test_recommendation_iterate() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.5, 1, 3),
            AuditRecommendation::Iterate
        );
    }

    #[test]
    fn test_recommendation_abort() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.2, 1, 3),
            AuditRecommendation::Abort
        );
    }

    #[test]
    fn test_recommendation_max_iterations_commit() {
        let auditor = DiamondAuditor::new(0.8);
        // Below threshold but at max iterations → commit (best effort)
        assert_eq!(
            auditor.determine_recommendation(0.5, 3, 3),
            AuditRecommendation::Commit
        );
    }

    #[test]
    fn test_build_result() {
        let auditor = DiamondAuditor::new(0.8);
        let result = auditor.build_result(
            0.9,
            vec![InvariantCheck {
                invariant_name: "symmetry".into(),
                conserved: true,
                evidence: "group preserved".into(),
            }],
            vec![],
            vec![],
            1,
            3,
        );
        assert!(result.passed);
        assert_eq!(result.recommendation, AuditRecommendation::Commit);
        assert_eq!(result.invariants.len(), 1);
    }

    // -----------------------------------------------------------------------
    // CandidateScorer tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_score_good_code() {
        let scorer = CandidateScorer::new(0.8);
        let code = r#"
import os
import sys
import json

def compute_result(data):
    result = json.loads(data)
    return result

class Processor:
    def __init__(self):
        self.data = []

    def run(self, input_data):
        parsed = compute_result(input_data)
        self.data.append(parsed)
        return self.data
"#
        .repeat(5); // Make it long enough

        let result = scorer.score(&code, None);
        assert!(
            result.score >= 0.7,
            "Good code should score well: {}",
            result.score
        );
        assert!(result.parseable);
        assert!(result.has_definitions);
        assert!(result.import_count >= 3);
    }

    #[test]
    fn test_score_short_code() {
        let scorer = CandidateScorer::new(0.8);
        let result = scorer.score("x = 1", None);
        assert!(result.score < 0.8, "Short code should score low");
        assert!(!result.has_definitions);
    }

    #[test]
    fn test_score_with_jester_critical() {
        let scorer = CandidateScorer::new(0.8);
        let code = "import os\ndef foo():\n    return os.getcwd()\n";
        let result = scorer.score(code, Some(r#"{"severity": "critical", "critique": "bad"}"#));
        let result_no_jester = scorer.score(code, None);
        assert!(
            result.score < result_no_jester.score,
            "Critical jester should reduce score"
        );
    }

    #[test]
    fn test_parseable_check_balanced() {
        let scorer = CandidateScorer::default();
        assert!(scorer.check_parseable("def foo():\n    return (1 + 2)"));
        assert!(!scorer.check_parseable("def foo():\n    return (1 + 2"));
    }

    // -----------------------------------------------------------------------
    // TrapDetectors tests
    // -----------------------------------------------------------------------

    #[test]
    fn test_elegant_nonsense_detected() {
        let code = r#"
from abc import ABC, abstractmethod
from typing import TypeVar, Generic, Protocol

T = TypeVar('T')

class AbstractBase(ABC, Generic[T]):
    @abstractmethod
    def process(self) -> T:
        raise NotImplementedError

class AnotherAbstract(Protocol):
    @abstractmethod
    def execute(self) -> None:
        raise NotImplementedError

class YetAnother(ABC):
    @abstractmethod
    def run(self) -> None:
        raise NotImplementedError

# One concrete return buried under all the abstraction
def helper():
    return 42
"#;
        assert!(
            TrapDetectors::check_elegant_nonsense(code),
            "Heavy abstraction with minimal concrete work should trigger"
        );
    }

    #[test]
    fn test_elegant_nonsense_not_triggered_for_real_code() {
        let code = r#"
def compute(x):
    return x * 2

def transform(data):
    return [compute(d) for d in data]

def aggregate(results):
    return sum(results)
"#;
        assert!(
            !TrapDetectors::check_elegant_nonsense(code),
            "Concrete code should not trigger elegant nonsense"
        );
    }

    #[test]
    fn test_attractor_loop_detected() {
        let code1 = "def foo():\n    x = 1\n    return x + 1\n";
        let code2 = "def foo():\n    x = 1\n    return x + 1\n";
        assert!(TrapDetectors::check_conceptual_attractor_loop(code1, code2));
    }

    #[test]
    fn test_attractor_loop_not_triggered() {
        let code1 = "def foo():\n    return 42\n";
        let code2 = "def bar():\n    x = compute()\n    return x * 2\n";
        assert!(!TrapDetectors::check_conceptual_attractor_loop(
            code1, code2
        ));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__diamond_audit.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__diamond_audit.rs bytes=13913 sha256=993113036883365427764d185c608b067080873a7e47f3c91f9cc36d833ac6ca


use serde::{Deserialize, Serialize};
use std::collections::HashSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AuditRecommendation {
    Commit,
    Iterate,
    Abort,
}

impl std::fmt::Display for AuditRecommendation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Commit => write!(f, "commit"),
            Self::Iterate => write!(f, "iterate"),
            Self::Abort => write!(f, "abort"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvariantCheck {
    pub invariant_name: String,
    pub conserved: bool,
    pub evidence: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymmetryAuditResult {
    pub quality_score: f64,
    pub invariants: Vec<InvariantCheck>,
    pub magic_gaps: Vec<String>,
    pub anomalies: Vec<String>,
    pub passed: bool,
    pub recommendation: AuditRecommendation,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CandidateScore {
    pub score: f64,
    pub issues: Vec<String>,
    pub recommendation: AuditRecommendation,
    pub parseable: bool,
    pub code_length: usize,
    pub import_count: usize,
    pub has_definitions: bool,
}

pub struct DiamondAuditor {
    pub quality_threshold: f64,
}

impl DiamondAuditor {
    pub fn new(quality_threshold: f64) -> Self {
        Self { quality_threshold }
    }

    pub fn determine_recommendation(
        &self,
        quality_score: f64,
        iteration: u32,
        max_iterations: u32,
    ) -> AuditRecommendation {
        if quality_score >= self.quality_threshold {
            AuditRecommendation::Commit
        } else if quality_score < 0.3 {
            AuditRecommendation::Abort
        } else if iteration >= max_iterations {
            AuditRecommendation::Commit // Best effort at max iterations
        } else {
            AuditRecommendation::Iterate
        }
    }

    pub fn build_result(
        &self,
        raw_quality: f64,
        raw_invariants: Vec<InvariantCheck>,
        magic_gaps: Vec<String>,
        anomalies: Vec<String>,
        iteration: u32,
        max_iterations: u32,
    ) -> SymmetryAuditResult {
        let quality_score = raw_quality.clamp(0.0, 1.0);
        let recommendation =
            self.determine_recommendation(quality_score, iteration, max_iterations);
        let passed = quality_score >= self.quality_threshold;

        SymmetryAuditResult {
            quality_score,
            invariants: raw_invariants,
            magic_gaps,
            anomalies,
            passed,
            recommendation,
        }
    }
}

impl Default for DiamondAuditor {
    fn default() -> Self {
        Self::new(0.8)
    }
}

pub struct CandidateScorer {
    pub quality_threshold: f64,
}

impl CandidateScorer {
    pub fn new(quality_threshold: f64) -> Self {
        Self { quality_threshold }
    }

    pub fn score(&self, code: &str, jester_output: Option<&str>) -> CandidateScore {
        let mut score: f64 = 0.0;
        let mut issues: Vec<String> = Vec::new();

        let parseable = self.check_parseable(code);
        if parseable {
            score += 0.5;
        } else {
            issues.push("Code appears to have syntax errors".to_string());
        }

        let code_len = code.trim().len();
        if code_len > 2000 {
            score += 0.2;
        } else if code_len > 500 {
            score += 0.15;
        } else if code_len > 100 {
            score += 0.1;
        } else {
            issues.push(format!("Very short code: {} chars", code_len));
        }

        let import_count = code.matches("import ").count();
        if import_count >= 3 {
            score += 0.1;
        } else if import_count >= 1 {
            score += 0.05;
        } else {
            issues.push("No imports found".to_string());
        }

        let has_def = code.contains("def ") || code.contains("class ");
        if has_def {
            score += 0.1;
        } else {
            issues.push("No function or class definitions".to_string());
        }

        if let Some(jester) = jester_output {
            let jester_lower = jester.to_lowercase();
            if jester_lower.contains("\"critical\"") {
                score -= 0.15;
                issues.push("Jester flagged CRITICAL severity".to_string());
            } else if jester_lower.contains("\"major\"") {
                score -= 0.05;
                issues.push("Jester flagged MAJOR severity".to_string());
            }
        }

        score = score.clamp(0.0, 1.0);

        let recommendation = if score >= self.quality_threshold {
            AuditRecommendation::Commit
        } else if score < 0.3 {
            AuditRecommendation::Abort
        } else {
            AuditRecommendation::Iterate
        };

        CandidateScore {
            score,
            issues,
            recommendation,
            parseable,
            code_length: code_len,
            import_count,
            has_definitions: has_def,
        }
    }

    fn check_parseable(&self, code: &str) -> bool {
        let code = code.trim();
        if code.is_empty() {
            return false;
        }

        let mut paren_depth: i32 = 0;
        let mut bracket_depth: i32 = 0;
        let mut brace_depth: i32 = 0;
        let mut in_string = false;
        let mut string_char = '"';

        for ch in code.chars() {
            if in_string {
                if ch == string_char {
                    in_string = false;
                }
                continue;
            }
            match ch {
                '"' | '\'' => {
                    in_string = true;
                    string_char = ch;
                }
                '(' => paren_depth += 1,
                ')' => paren_depth -= 1,
                '[' => bracket_depth += 1,
                ']' => bracket_depth -= 1,
                '{' => brace_depth += 1,
                '}' => brace_depth -= 1,
                _ => {}
            }
            if paren_depth < 0 || bracket_depth < 0 || brace_depth < 0 {
                return false;
            }
        }

        paren_depth == 0 && bracket_depth == 0 && brace_depth == 0
    }
}

impl Default for CandidateScorer {
    fn default() -> Self {
        Self::new(0.8)
    }
}

pub struct TrapDetectors;

impl TrapDetectors {
    pub fn check_elegant_nonsense(code: &str) -> bool {
        let abstract_markers: HashSet<&str> = [
            "metaclass=",
            "ABC",
            "abstractmethod",
            "Protocol",
            "TypeVar",
            "Generic[",
            "NotImplementedError",
        ]
        .into_iter()
        .collect();

        let mut abstract_count = 0;
        let mut concrete_count = 0;

        for line in code.lines() {
            let trimmed = line.trim();
            if abstract_markers.iter().any(|m| trimmed.contains(m)) {
                abstract_count += 1;
            }
            if trimmed.starts_with("return ") && !trimmed.contains("NotImplementedError") {
                concrete_count += 1;
            }
        }

        abstract_count > 3 && concrete_count > 0 && abstract_count > concrete_count * 3
    }

    pub fn check_conceptual_attractor_loop(current: &str, previous: &str) -> bool {
        if current.is_empty() || previous.is_empty() {
            return false;
        }

        let normalize = |s: &str| -> String {
            s.lines()
                .map(|l| l.trim())
                .filter(|l| !l.is_empty() && !l.starts_with('#'))
                .collect::<Vec<_>>()
                .join("\n")
                .to_lowercase()
        };

        let norm_current = normalize(current);
        let norm_previous = normalize(previous);

        if norm_current.is_empty() || norm_previous.is_empty() {
            return false;
        }

        let current_lines: HashSet<&str> = norm_current.lines().collect();
        let previous_lines: HashSet<&str> = norm_previous.lines().collect();
        let shared = current_lines.intersection(&previous_lines).count();
        let max_lines = current_lines.len().max(previous_lines.len());

        if max_lines == 0 {
            return false;
        }

        let similarity = shared as f64 / max_lines as f64;
        similarity > 0.8
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_recommendation_commit() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.85, 1, 3),
            AuditRecommendation::Commit
        );
    }

    #[test]
    fn test_recommendation_iterate() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.5, 1, 3),
            AuditRecommendation::Iterate
        );
    }

    #[test]
    fn test_recommendation_abort() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.2, 1, 3),
            AuditRecommendation::Abort
        );
    }

    #[test]
    fn test_recommendation_max_iterations_commit() {
        let auditor = DiamondAuditor::new(0.8);
        assert_eq!(
            auditor.determine_recommendation(0.5, 3, 3),
            AuditRecommendation::Commit
        );
    }

    #[test]
    fn test_build_result() {
        let auditor = DiamondAuditor::new(0.8);
        let result = auditor.build_result(
            0.9,
            vec![InvariantCheck {
                invariant_name: "symmetry".into(),
                conserved: true,
                evidence: "group preserved".into(),
            }],
            vec![],
            vec![],
            1,
            3,
        );
        assert!(result.passed);
        assert_eq!(result.recommendation, AuditRecommendation::Commit);
        assert_eq!(result.invariants.len(), 1);
    }

    #[test]
    fn test_score_good_code() {
        let scorer = CandidateScorer::new(0.8);
        let code = r#"
import os
import sys
import json

def compute_result(data):
    result = json.loads(data)
    return result

class Processor:
    def __init__(self):
        self.data = []

    def run(self, input_data):
        parsed = compute_result(input_data)
        self.data.append(parsed)
        return self.data
"#
        .repeat(5); // Make it long enough

        let result = scorer.score(&code, None);
        assert!(
            result.score >= 0.7,
            "Good code should score well: {}",
            result.score
        );
        assert!(result.parseable);
        assert!(result.has_definitions);
        assert!(result.import_count >= 3);
    }

    #[test]
    fn test_score_short_code() {
        let scorer = CandidateScorer::new(0.8);
        let result = scorer.score("x = 1", None);
        assert!(result.score < 0.8, "Short code should score low");
        assert!(!result.has_definitions);
    }

    #[test]
    fn test_score_with_jester_critical() {
        let scorer = CandidateScorer::new(0.8);
        let code = "import os\ndef foo():\n    return os.getcwd()\n";
        let result = scorer.score(code, Some(r#"{"severity": "critical", "critique": "bad"}"#));
        let result_no_jester = scorer.score(code, None);
        assert!(
            result.score < result_no_jester.score,
            "Critical jester should reduce score"
        );
    }

    #[test]
    fn test_parseable_check_balanced() {
        let scorer = CandidateScorer::default();
        assert!(scorer.check_parseable("def foo():\n    return (1 + 2)"));
        assert!(!scorer.check_parseable("def foo():\n    return (1 + 2"));
    }

    #[test]
    fn test_elegant_nonsense_detected() {
        let code = r#"
from abc import ABC, abstractmethod
from typing import TypeVar, Generic, Protocol

T = TypeVar('T')

class AbstractBase(ABC, Generic[T]):
    @abstractmethod
    def process(self) -> T:
        raise NotImplementedError

class AnotherAbstract(Protocol):
    @abstractmethod
    def execute(self) -> None:
        raise NotImplementedError

class YetAnother(ABC):
    @abstractmethod
    def run(self) -> None:
        raise NotImplementedError

# One concrete return buried under all the abstraction
def helper():
    return 42
"#;
        assert!(
            TrapDetectors::check_elegant_nonsense(code),
            "Heavy abstraction with minimal concrete work should trigger"
        );
    }

    #[test]
    fn test_elegant_nonsense_not_triggered_for_real_code() {
        let code = r#"
def compute(x):
    return x * 2

def transform(data):
    return [compute(d) for d in data]

def aggregate(results):
    return sum(results)
"#;
        assert!(
            !TrapDetectors::check_elegant_nonsense(code),
            "Concrete code should not trigger elegant nonsense"
        );
    }

    #[test]
    fn test_attractor_loop_detected() {
        let code1 = "def foo():\n    x = 1\n    return x + 1\n";
        let code2 = "def foo():\n    x = 1\n    return x + 1\n";
        assert!(TrapDetectors::check_conceptual_attractor_loop(code1, code2));
    }

    #[test]
    fn test_attractor_loop_not_triggered() {
        let code1 = "def foo():\n    return 42\n";
        let code2 = "def bar():\n    x = compute()\n    return x * 2\n";
        assert!(!TrapDetectors::check_conceptual_attractor_loop(
            code1, code2
        ));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__diamond_audit.rs
