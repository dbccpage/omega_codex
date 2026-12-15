// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_04__tower_placer.rs bytes=11119 sha256=7e13fd67b097100ff7eb32ad83b48a89824723a1fb2d7636c365302568340ae2
//! --- yaml
//! title: tower_placer
//! file_name: tower_placer.rs
//! file_location: omega_core/src/compiler/tower_placer.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! description: >
//!   Computes Tower Lambda addresses from .atp source metadata.
//!   Reads the `// LXXX` header comment from .atp files and validates
//!   the declared address against the algebraic tier structure.
//!   Part of the AutoP → Lean → Tower pipeline (the "Kan arrow").
//! content_hash: 0000000000000000000000000000000000000000000000000000000000000000
//! version: 1
//! ---
//!
//! # Tower Placer
//!
//! Given an `.atp` source file, extract the Lambda address from the header
//! comment and validate it against the Tower's tier structure.
//!
//! The `.atp` textbook convention is:
//! ```text
//! // L001: Power Series
//! // Domain: Series Analysis
//! // Dependency: None (Base Tier 1 Kernel)
//! ```
//!
//! The first line declares the Lambda address. This module parses it,
//! validates the tier, and returns a `TowerAddress` for the emitter.

use serde::{Deserialize, Serialize};

/// A resolved Tower Lambda address.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TowerAddress {
    /// Primary Lambda number (e.g., 1 for L001).
    pub lambda: usize,
    /// Optional sub-Lambda suffix (e.g., Some(0) for L001_0).
    pub sub: Option<usize>,
    /// Computed tier from the address.
    pub tier: usize,
    /// The directory name (e.g., "l001" or "l001_0").
    pub dir_name: String,
    /// Human-readable description from the header.
    pub description: String,
    /// Domain from the header.
    pub domain: String,
    /// Dependencies from the header.
    pub dependencies: Vec<String>,
}

/// Errors from address extraction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PlacementError {
    /// No `// LXXX` header found in source.
    NoAddressHeader,
    /// Could not parse the Lambda number.
    MalformedAddress(String),
    /// Address conflicts with existing Lambda.
    AddressOccupied(String),
}

impl std::fmt::Display for PlacementError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PlacementError::NoAddressHeader => write!(f, "No // LXXX header found in .atp source"),
            PlacementError::MalformedAddress(s) => write!(f, "Malformed Lambda address: {}", s),
            PlacementError::AddressOccupied(s) => write!(f, "Lambda address occupied: {}", s),
        }
    }
}

impl std::error::Error for PlacementError {}

/// Extract a `TowerAddress` from raw `.atp` source text.
///
/// Parses the header comment block for:
/// - `// LXXX[_Y]: Description` → lambda number, sub-lambda, description
/// - `// Domain: ...` → domain  
/// - `// Dependency: ...` → dependencies
pub fn extract_address(source: &str) -> Result<TowerAddress, PlacementError> {
    let mut lambda_line = None;
    let mut domain = String::new();
    let mut dependencies = Vec::new();

    {
        let mut __iter = (source.lines()).into_iter();
        loop {
            match __iter.next() {
                Some(line) => {
                    let trimmed = line.trim();

                    // Match `// LXXX...` or `// L0XX...`
                    if trimmed.starts_with("// L") && lambda_line.is_none() {
                        // Check it's a Lambda header, not just any comment starting with L
                        let after_l = &trimmed[4..];
                        if after_l.starts_with(|c: char| c.is_ascii_digit()) {
                            lambda_line = Some(trimmed.to_string());
                        }
                    }

                    if trimmed.starts_with("// Domain:") {
                        domain = trimmed["// Domain:".len()..].trim().to_string();
                    }

                    if trimmed.starts_with("// Dependency:") {
                        let deps_str = trimmed["// Dependency:".len()..].trim();
                        if !deps_str.to_lowercase().contains("none") {
                            dependencies = deps_str
                                .split(',')
                                .map(|s| s.trim().to_string())
                                .filter(|s| !s.is_empty())
                                .collect();
                        }
                    }

                    // Stop at first non-comment line
                    if !trimmed.starts_with("//") && !trimmed.is_empty() {
                        break;
                    }
                }
                None => break,
            }
        }
    }

    let header = lambda_line.ok_or(PlacementError::NoAddressHeader)?;

    // Parse "// L001: Power Series" or "// L001_0: Series Evaluation"
    let after_prefix = &header[4..]; // skip "// L"
    parse_lambda_header(after_prefix, &domain, &dependencies)
}

/// Parse the Lambda address from the header string after `// L`.
fn parse_lambda_header(
    s: &str,
    domain: &str,
    dependencies: &[String],
) -> Result<TowerAddress, PlacementError> {
    // Find the colon separator
    let (addr_part, desc_part) = match s.find(':') {
        Some(pos) => (&s[..pos], s[pos + 1..].trim()),
        None => (s.trim(), ""),
    };

    let addr = addr_part.trim();

    // Parse "001" or "001_0"
    let (lambda, sub) = if let Some(underscore_pos) = addr.find('_') {
        let main_str = &addr[..underscore_pos];
        let sub_str = &addr[underscore_pos + 1..];
        let main: usize = main_str
            .parse()
            .map_err(|_| PlacementError::MalformedAddress(addr.to_string()))?;
        let sub: usize = sub_str
            .parse()
            .map_err(|_| PlacementError::MalformedAddress(addr.to_string()))?;
        (main, Some(sub))
    } else {
        let main: usize = addr
            .parse()
            .map_err(|_| PlacementError::MalformedAddress(addr.to_string()))?;
        (main, None)
    };

    let dir_name = match sub {
        Some(s) => format!("l{:03}_{}", lambda, s),
        None => format!("l{:03}", lambda),
    };

    let tier = compute_tier(lambda);

    Ok(TowerAddress {
        lambda,
        sub,
        tier,
        dir_name,
        description: desc_part.to_string(),
        domain: domain.to_string(),
        dependencies: dependencies.to_vec(),
    })
}

/// Compute the Tower tier from a Lambda number.
///
/// Tier structure (from tiers.yaml):
///   Tier 0:  L000-L011  (Foundation)
///   Tier 1:  L012-L028  (Core Analysis)
///   Tier 2:  L029-L040  (Algebra & Topology)
///   Tier 3:  L041-L060  (Applied Mathematics)
///   Tier 4:  L061-L079  (Advanced Structures)
///   Tier 5:  L080-L096  (Quantum Foundations)
///   Tier 6:  L097-L108  (Quantum Engine)
///   Tier 7:  L109-L140  (Physics)
///   Tier 8:  L141-L160  (Infrastructure)  
///   Tier 9:  L161-L175  (Governance)
pub fn compute_tier(lambda: usize) -> usize {
    match lambda {
        0..=11 => 0,
        12..=28 => 1,
        29..=40 => 2,
        41..=60 => 3,
        61..=79 => 4,
        80..=96 => 5,
        97..=108 => 6,
        109..=140 => 7,
        141..=160 => 8,
        161..=175 => 9,
        _ => 10, // beyond current Tower
    }
}

/// Construct the filesystem path for a Lambda from its address.
pub fn lambda_path(tower_root: &str, addr: &TowerAddress) -> String {
    format!("{}/ascent/algebra/lambdas/{}", tower_root, addr.dir_name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_extract_simple_address() {
        let source = r#"// L001: Power Series
// Domain: Series Analysis — radius of convergence
// Dependency: None (Base Tier 1 Kernel)

sheaf FormalPowerSeries(Field) where
"#;
        let addr = extract_address(source).unwrap();
        assert_eq!(addr.lambda, 1);
        assert_eq!(addr.sub, None);
        assert_eq!(addr.tier, 0);
        assert_eq!(addr.dir_name, "l001");
        assert_eq!(addr.description, "Power Series");
        assert!(addr.domain.contains("Series Analysis"));
    }

    #[test]
    fn test_extract_sub_lambda() {
        let source = "// L001_0: Series Evaluation\n// Domain: Analysis\n";
        let addr = extract_address(source).unwrap();
        assert_eq!(addr.lambda, 1);
        assert_eq!(addr.sub, Some(0));
        assert_eq!(addr.dir_name, "l001_0");
    }

    #[test]
    fn test_extract_with_dependencies() {
        let source = "// L041: Neural Networks\n// Domain: ML\n// Dependency: L013, L014\n";
        let addr = extract_address(source).unwrap();
        assert_eq!(addr.lambda, 41);
        assert_eq!(addr.tier, 3);
        assert_eq!(addr.dependencies, vec!["L013", "L014"]);
    }

    #[test]
    fn test_no_header_returns_error() {
        let source = "sheaf FormalPowerSeries(Field) where\n";
        assert!(matches!(
            extract_address(source),
            Err(PlacementError::NoAddressHeader)
        ));
    }

    #[test]
    fn test_high_tier_lambda() {
        let source = "// L166: Susskind Holographic Duality\n// Domain: Physics\n";
        let addr = extract_address(source).unwrap();
        assert_eq!(addr.lambda, 166);
        assert_eq!(addr.tier, 9);
        assert_eq!(addr.dir_name, "l166");
    }

    #[test]
    fn test_compute_tier_boundaries() {
        assert_eq!(compute_tier(0), 0);
        assert_eq!(compute_tier(11), 0);
        assert_eq!(compute_tier(12), 1);
        assert_eq!(compute_tier(28), 1);
        assert_eq!(compute_tier(29), 2);
        assert_eq!(compute_tier(97), 6);
        assert_eq!(compute_tier(161), 9);
        assert_eq!(compute_tier(200), 10);
    }

    #[test]
    fn test_lambda_path() {
        let addr = TowerAddress {
            lambda: 41,
            sub: None,
            tier: 3,
            dir_name: "l041".to_string(),
            description: "Neural Networks".to_string(),
            domain: "ML".to_string(),
            dependencies: vec![],
        };
        let path = lambda_path("src", &addr);
        assert_eq!(path, "src/ascent/algebra/lambdas/l041");
    }

    #[test]
    fn test_lambda_path_with_sub() {
        let addr = TowerAddress {
            lambda: 1,
            sub: Some(0),
            tier: 0,
            dir_name: "l001_0".to_string(),
            description: "".to_string(),
            domain: "".to_string(),
            dependencies: vec![],
        };
        let path = lambda_path("src", &addr);
        assert_eq!(path, "src/ascent/algebra/lambdas/l001_0");
    }

    #[test]
    fn test_none_dependency() {
        let source = "// L005: Differentiation\n// Domain: Calculus\n// Dependency: None\n";
        let addr = extract_address(source).unwrap();
        assert!(addr.dependencies.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_04__tower_placer.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__tower_placer.rs bytes=65 sha256=069155d09c4dd5507ebe347f1d1bb7d2c7a25d74bd18314497ba73170f806a28
pub use crate::ascent::theory::metas::meta_04::tower_placer::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__tower_placer.rs
