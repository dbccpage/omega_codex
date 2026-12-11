//! The census manifest: which tracked files are excluded from the live count,
//! and the Python budget.
//!
//! Each rule names a class and the conditions a path must meet; a path takes the
//! class of the first rule it meets, and is `live` when it meets none. The ratio
//! that the target counts (decided by Jeremy on 2026-10-27) is live Rust to live
//! Python. AuthorityEffect: None.

use serde::{Deserialize, Serialize};

pub const SCHEMA: &str = "omega.language_census.v1";
pub const LIVE: &str = "live";

/// One exclusion rule. Every field that is present must match.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub class: String,
    /// The path starts with one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub path_prefixes: Vec<String>,
    /// Some directory segment of the path is one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dir_segments: Vec<String>,
    /// Some directory segment of the path starts with one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dir_segment_prefixes: Vec<String>,
    /// The file name starts with one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub file_prefixes: Vec<String>,
    /// The file name ends with one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub file_suffixes: Vec<String>,
    /// The file name is one of these.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub file_names: Vec<String>,
    /// Why the class is excluded.
    pub reason: String,
}

impl Rule {
    /// A rule with no condition would exclude everything; the manifest refuses it.
    pub fn has_condition(&self) -> bool {
        !(self.path_prefixes.is_empty()
            && self.dir_segments.is_empty()
            && self.dir_segment_prefixes.is_empty()
            && self.file_prefixes.is_empty()
            && self.file_suffixes.is_empty()
            && self.file_names.is_empty())
    }

    pub fn matches(&self, path: &str) -> bool {
        let (dirs, name) = match path.rsplit_once('/') {
            Some((d, n)) => (d.split('/').collect::<Vec<_>>(), n),
            None => (Vec::new(), path),
        };
        let any = |list: &[String], f: &dyn Fn(&str) -> bool| list.is_empty() || list.iter().any(|x| f(x));
        any(&self.path_prefixes, &|p| path.starts_with(p))
            && any(&self.dir_segments, &|s| dirs.iter().any(|d| *d == s))
            && any(&self.dir_segment_prefixes, &|s| dirs.iter().any(|d| d.starts_with(s)))
            && any(&self.file_prefixes, &|p| name.starts_with(p))
            && any(&self.file_suffixes, &|s| name.ends_with(s))
            && any(&self.file_names, &|n| name == n)
    }
}

/// The shrink-only budget.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budget {
    /// Live Python code lines may not exceed this, and a change may not raise it.
    pub python_live_max: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: String,
    pub authority_effect: String,
    pub decision: String,
    /// The target as `rust:python`, e.g. "4:1"; reported, not enforced.
    pub target_ratio: String,
    pub rules: Vec<Rule>,
    pub budget: Budget,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ManifestError {
    Parse(String),
    Schema(String),
    AuthorityEffect(String),
    EmptyRule(usize),
    LiveIsReserved(usize),
    TargetRatio(String),
}

impl std::fmt::Display for ManifestError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parse(e) => write!(f, "manifest does not parse: {e}"),
            Self::Schema(s) => write!(f, "manifest schema is {s:?}, expected {SCHEMA:?}"),
            Self::AuthorityEffect(s) => write!(f, "authority_effect is {s:?}, expected \"None\""),
            Self::EmptyRule(i) => write!(f, "rule {i} has no condition and would exclude every file"),
            Self::LiveIsReserved(i) => write!(f, "rule {i} uses the reserved class \"live\""),
            Self::TargetRatio(s) => write!(f, "target_ratio {s:?} is not two positive integers a:b"),
        }
    }
}

impl Manifest {
    pub fn parse(text: &str) -> Result<Self, ManifestError> {
        let manifest: Self = serde_json::from_str(text).map_err(|e| ManifestError::Parse(e.to_string()))?;
        if manifest.schema != SCHEMA {
            return Err(ManifestError::Schema(manifest.schema));
        }
        if manifest.authority_effect != "None" {
            return Err(ManifestError::AuthorityEffect(manifest.authority_effect));
        }
        for (i, rule) in manifest.rules.iter().enumerate() {
            if !rule.has_condition() {
                return Err(ManifestError::EmptyRule(i));
            }
            if rule.class == LIVE {
                return Err(ManifestError::LiveIsReserved(i));
            }
        }
        manifest.target()?;
        Ok(manifest)
    }

    /// The target ratio as (rust, python) positive integers.
    pub fn target(&self) -> Result<(u64, u64), ManifestError> {
        let bad = || ManifestError::TargetRatio(self.target_ratio.clone());
        let (a, b) = self.target_ratio.split_once(':').ok_or_else(bad)?;
        let a: u64 = a.trim().parse().map_err(|_| bad())?;
        let b: u64 = b.trim().parse().map_err(|_| bad())?;
        if a == 0 || b == 0 {
            return Err(bad());
        }
        Ok((a, b))
    }

    pub fn classify(&self, path: &str) -> &str {
        self.rules
            .iter()
            .find(|r| r.matches(path))
            .map(|r| r.class.as_str())
            .unwrap_or(LIVE)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(class: &str) -> Rule {
        Rule {
            class: class.into(),
            path_prefixes: vec![],
            dir_segments: vec![],
            dir_segment_prefixes: vec![],
            file_prefixes: vec![],
            file_suffixes: vec![],
            file_names: vec![],
            reason: "r".into(),
        }
    }

    #[test]
    fn rule_fields_are_conjunctive() {
        let mut r = rule("generated");
        r.path_prefixes = vec!["gov/_law/".into()];
        r.file_suffixes = vec!["_contract.py".into()];
        assert!(r.matches("gov/_law/10_math/x_contract.py"));
        assert!(!r.matches("gov/_law/twin_check.py"));
        assert!(!r.matches("other/x_contract.py"));
    }

    #[test]
    fn dir_segments_do_not_match_file_name() {
        let mut r = rule("test");
        r.dir_segments = vec!["tests".into()];
        assert!(r.matches("a/tests/b.py"));
        assert!(!r.matches("a/tests.py"));
        let mut p = rule("frozen");
        p.dir_segment_prefixes = vec!["historical_evidence".into()];
        assert!(p.matches("ops/receipts/historical_evidence_20261011/x.py"));
    }

    #[test]
    fn first_matching_rule_wins_and_default_is_live() {
        let mut a = rule("mirror");
        a.path_prefixes = vec![".claude/".into()];
        let mut b = rule("test");
        b.file_prefixes = vec!["test_".into()];
        let m = Manifest {
            schema: SCHEMA.into(),
            authority_effect: "None".into(),
            decision: "d".into(),
            target_ratio: "4:1".into(),
            rules: vec![a, b],
            budget: Budget { python_live_max: 0 },
        };
        assert_eq!(m.classify(".claude/x/test_y.py"), "mirror");
        assert_eq!(m.classify("pkg/test_y.py"), "test");
        assert_eq!(m.classify("pkg/y.py"), LIVE);
    }

    #[test]
    fn parse_refuses_empty_rule_live_class_and_bad_ratio() {
        let base = |rules: &str, ratio: &str| {
            format!(
                "{{\"schema\":\"{SCHEMA}\",\"authority_effect\":\"None\",\"decision\":\"d\",\"target_ratio\":\"{ratio}\",\"rules\":{rules},\"budget\":{{\"python_live_max\":1}}}}"
            )
        };
        assert_eq!(
            Manifest::parse(&base("[{\"class\":\"x\",\"reason\":\"r\"}]", "4:1")),
            Err(ManifestError::EmptyRule(0))
        );
        assert_eq!(
            Manifest::parse(&base("[{\"class\":\"live\",\"file_names\":[\"a.py\"],\"reason\":\"r\"}]", "4:1")),
            Err(ManifestError::LiveIsReserved(0))
        );
        assert!(matches!(Manifest::parse(&base("[]", "4:0")), Err(ManifestError::TargetRatio(_))));
        assert!(Manifest::parse(&base("[]", "4:1")).is_ok());
    }
}
