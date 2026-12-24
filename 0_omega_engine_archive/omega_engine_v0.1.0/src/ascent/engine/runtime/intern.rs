//! --- yaml
//! title: omega_engine_intern
//! file_name: omega_engine_intern.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/omega_engine_intern.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Header Integrity / Sandbox / Rule Proposal
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent/lambdas/l108/intern.rs
//! content_hash: 8c5dd86a1358ed6c76365f356067d8e53839c3d96150962de577d6edea967c49
//! version: 2
//! ---
//! # The Intern — Margarita
//!
//! Two mandates:
//!
//! ## 1. Blueprint Sandbox (original role)
//! Evaluates the topological safety of Abadonna's synthesized Lambda Blueprints.
//! Checks for unsafe code, non-termination, unbounded mutability, and IO leaks.
//!
//! ## 2. Header Integrity System (new role — replaces `run_omega.py stamp`)
//! Every file in the kernel must have a **Sovereign Header** (RULE 001).
//! Margarita:
//! - **Scans** every `.rs`, `.py`, `.md`, `.yaml` file for presence of a header
//! - **Hashes** file content (BLAKE3) and stores the hash in the header
//! - **Verifies** that content hasn't changed since the last stamp (tamper detection)
//! - **Stamps** missing headers with a template
//! - **Proposes rules** when she detects recurring structural patterns
//!
//! The hash acts like a compiler checkpoint:
//! **If the content changed but the hash doesn't match → HALT.**

use crate::omega_engine::config::InternConfig;
use crate::omega_engine::omega_engine_motifs::ObstructionMotif;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

// ============================================================================
// 1. BLUEPRINT SANDBOX (original Margarita)
// ============================================================================

#[derive(Debug)]
pub enum MargaritaVeto {
    UnboundedMutability,
    NonTerminationRisk,
    UnsafeCodeDetected,
    ImperativeIO,
}

pub struct MargaritaSandbox {
    config: InternConfig,
}

impl MargaritaSandbox {
    pub fn new(config: InternConfig) -> Self {
        Self { config }
    }

    pub fn audit_blueprint(&self, blueprint_file: impl AsRef<Path>) -> Result<(), MargaritaVeto> {
        let code =
            fs::read_to_string(blueprint_file.as_ref()).map_err(|_| MargaritaVeto::ImperativeIO)?;

        if self
            .config
            .unsafe_keywords
            .iter()
            .any(|kw| code.contains(kw))
        {
            return Err(MargaritaVeto::UnsafeCodeDetected);
        }
        if self
            .config
            .non_termination_keywords
            .iter()
            .any(|kw| code.contains(kw))
        {
            return Err(MargaritaVeto::NonTerminationRisk);
        }

        let allow_muts = &self.config.allowed_mutations;
        let mut_instances: Vec<_> = code.match_indices("&mut").collect();
        for (idx, _) in mut_instances {
            let context = &code[idx..std::cmp::min(idx + 25, code.len())];
            if !allow_muts.iter().any(|allowed| context.contains(allowed)) {
                return Err(MargaritaVeto::UnboundedMutability);
            }
        }

        if self
            .config
            .blocked_io_keywords
            .iter()
            .any(|kw| code.contains(kw))
        {
            return Err(MargaritaVeto::ImperativeIO);
        }

        Ok(())
    }

    pub fn vet_motif(&self, motif: &ObstructionMotif) -> bool {
        !self
            .config
            .tautology_motifs
            .iter()
            .any(|kw| motif.subgraph_signature.contains(kw))
    }
}

// ============================================================================
// 2. HEADER INTEGRITY SYSTEM (RULE 001 Enforcement)
// ============================================================================

/// The expected fields in a Sovereign Header (RULE 001).
const REQUIRED_HEADER_FIELDS: &[&str] = &[
    "title",
    "file_name",
    "file_location",
    "status",
    "invariance_level",
    "logic_system",
    "substrate",
];

/// Result of scanning a single file for header compliance.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeaderReport {
    pub file_path: String,
    pub has_header: bool,
    pub missing_fields: Vec<String>,
    /// BLAKE3 hash of the file content (excluding the header block itself)
    pub content_hash: String,
    /// Hash stored in the header (if present)
    pub stored_hash: Option<String>,
    /// Whether the stored hash matches the computed hash
    pub hash_valid: bool,
    /// Whether the file is compliant with RULE 001
    pub compliant: bool,
    /// Whether tampering was detected (hash mismatch)
    pub tampered: bool,
}

/// Result of a full kernel header scan.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HeaderAuditResult {
    pub total_files: usize,
    pub compliant_files: usize,
    pub missing_header: usize,
    pub incomplete_header: usize,
    pub tampered_files: usize,
    pub files: Vec<HeaderReport>,
    pub compliance_score: f64,
    /// Proposed rules from detected patterns
    pub proposed_rules: Vec<ProposedRule>,
}

/// A rule proposed by Margarita based on detected patterns.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProposedRule {
    pub pattern: String,
    pub occurrences: usize,
    pub proposed_text: String,
    pub severity: String,
}

/// The Header Integrity Engine — Margarita's new mandate.
pub struct HeaderIntegrityEngine {
    /// Root directory of the kernel to scan
    pub kernel_root: PathBuf,
    /// File extensions to check
    pub extensions: Vec<String>,
}

impl HeaderIntegrityEngine {
    pub fn new(kernel_root: impl Into<PathBuf>) -> Self {
        Self {
            kernel_root: kernel_root.into(),
            extensions: vec![
                "rs".into(),
                "py".into(),
                "md".into(),
                "yaml".into(),
                "toml".into(),
            ],
        }
    }

    /// Run the full header audit across the kernel.
    pub fn audit_headers(&self) -> Result<HeaderAuditResult, String> {
        let files = self.find_source_files(&self.kernel_root);
        let mut reports = Vec::with_capacity(files.len());

        for file_path in &files {
            if let Ok(report) = self.check_file(file_path) {
                reports.push(report);
            }
        }

        let total = reports.len();
        let compliant = reports.iter().filter(|r| r.compliant).count();
        let missing = reports.iter().filter(|r| !r.has_header).count();
        let incomplete = reports
            .iter()
            .filter(|r| r.has_header && !r.missing_fields.is_empty())
            .count();
        let tampered = reports.iter().filter(|r| r.tampered).count();

        let compliance_score = if total > 0 {
            compliant as f64 / total as f64
        } else {
            0.0
        };

        // Propose rules from patterns
        let proposed_rules = self.propose_rules(&reports);

        Ok(HeaderAuditResult {
            total_files: total,
            compliant_files: compliant,
            missing_header: missing,
            incomplete_header: incomplete,
            tampered_files: tampered,
            files: reports,
            compliance_score,
            proposed_rules,
        })
    }

    /// Check a single file for RULE 001 compliance.
    fn check_file(&self, file_path: &Path) -> Result<HeaderReport, String> {
        let content = fs::read_to_string(file_path)
            .map_err(|e| format!("Cannot read {}: {}", file_path.display(), e))?;

        let ext = file_path.extension().and_then(|s| s.to_str()).unwrap_or("");

        // Compute content hash (BLAKE3 of everything AFTER the header)
        let (header_block, body) = Self::split_header_body(&content, ext);
        let content_hash = blake3::hash(body.as_bytes()).to_hex().to_string();
        let content_hash_short = content_hash[..16].to_string();

        let has_header = header_block.is_some();
        let mut missing_fields = Vec::new();
        let mut stored_hash: Option<String> = None;

        if let Some(ref header) = header_block {
            // Check for required fields
            for field in REQUIRED_HEADER_FIELDS {
                if !header.contains(field) {
                    missing_fields.push(field.to_string());
                }
            }
            // Extract stored content_hash if present
            if let Some(pos) = header.find("content_hash:") {
                let rest = &header[pos + 13..];
                if let Some(end) = rest.find('\n') {
                    stored_hash = Some(rest[..end].trim().trim_matches('"').to_string());
                }
            }
        } else {
            missing_fields = REQUIRED_HEADER_FIELDS
                .iter()
                .map(|s| s.to_string())
                .collect();
        }

        let hash_valid = match &stored_hash {
            Some(h) if !h.is_empty() && h != "pending" => h == &content_hash_short,
            _ => false, // No hash stored or pending
        };

        let tampered = stored_hash.is_some()
            && stored_hash.as_deref() != Some("pending")
            && stored_hash.as_deref() != Some("")
            && !hash_valid;

        let compliant = has_header && missing_fields.is_empty();

        Ok(HeaderReport {
            file_path: file_path.display().to_string(),
            has_header,
            missing_fields,
            content_hash: content_hash_short,
            stored_hash,
            hash_valid,
            compliant,
            tampered,
        })
    }

    /// Split a file into its header block and body.
    /// Returns (Some(header_text), body) or (None, full_content).
    fn split_header_body(content: &str, ext: &str) -> (Option<String>, String) {
        match ext {
            "rs" => {
                // Rust: header is `// --- yaml` ... `// ---` or `//! ---` ... `//! ---`
                if content.starts_with("// --- yaml")
                    || content.starts_with("//! --- yaml")
                    || content.starts_with("// ---\n")
                    || content.starts_with("//! ---\n")
                {
                    // Find the closing `// ---` or `//! ---`
                    let prefix = if content.starts_with("//!") {
                        "//!"
                    } else {
                        "//"
                    };
                    let closer = format!("{} ---", prefix);
                    if let Some(end_pos) = content[3..].find(&closer) {
                        let header_end = end_pos + 3 + closer.len();
                        let header = content[..header_end].to_string();
                        let body = content[header_end..].to_string();
                        return (Some(header), body);
                    }
                }
                (None, content.to_string())
            }
            "py" => {
                // Python: header is `"""` + YAML + `"""`
                if content.starts_with("\"\"\"") || content.starts_with("# --- yaml") {
                    if let Some(end) = content[3..].find("\"\"\"") {
                        let header_end = end + 6;
                        let header = content[..header_end].to_string();
                        let body = content[header_end..].to_string();
                        return (Some(header), body);
                    }
                }
                (None, content.to_string())
            }
            "md" | "yaml" | "toml" => {
                // Markdown/YAML: header is `--- yaml` ... `---`
                if content.starts_with("---") || content.starts_with("# ---") {
                    let search_start = if content.starts_with("# ---") { 5 } else { 3 };
                    if let Some(end) = content[search_start..].find("\n---") {
                        let header_end = search_start + end + 4;
                        let header = content[..header_end].to_string();
                        let body = content[header_end..].to_string();
                        return (Some(header), body);
                    }
                }
                (None, content.to_string())
            }
            _ => (None, content.to_string()),
        }
    }

    /// Stamp a header into a file that's missing one. Returns true if stamped.
    pub fn stamp_file(&self, file_path: &Path) -> Result<bool, String> {
        let content = fs::read_to_string(file_path).map_err(|e| format!("Cannot read: {}", e))?;

        let ext = file_path.extension().and_then(|s| s.to_str()).unwrap_or("");

        let (header, _) = Self::split_header_body(&content, ext);
        if header.is_some() {
            return Ok(false); // Already has header
        }

        let file_name = file_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown");
        let title = file_name.split('.').next().unwrap_or("unknown");
        let content_hash = blake3::hash(content.as_bytes()).to_hex().to_string();
        let hash_short = &content_hash[..16];

        let substrate = match ext {
            "rs" => "Rust",
            "py" => "Python",
            "md" => "Markdown",
            "yaml" | "yml" => "YAML",
            "toml" => "TOML",
            _ => "Unknown",
        };

        let header_text = match ext {
            "rs" => format!(
                "// --- yaml\n\
                 // title: {}\n\
                 // file_name: {}\n\
                 // file_location: {}\n\
                 // status: Goo\n\
                 // invariance_level: Tier 0\n\
                 // logic_system: Pending Classification\n\
                 // substrate: {}\n\
                 // content_hash: \"{}\"\n\
                 // ---\n\n",
                title,
                file_name,
                file_path.display(),
                substrate,
                hash_short
            ),
            "py" => format!(
                "\"\"\"\n\
                 --- yaml\n\
                 title: {}\n\
                 file_name: {}\n\
                 file_location: {}\n\
                 status: Goo\n\
                 invariance_level: Tier 0\n\
                 logic_system: Pending Classification\n\
                 substrate: {}\n\
                 content_hash: \"{}\"\n\
                 ---\n\
                 \"\"\"\n\n",
                title,
                file_name,
                file_path.display(),
                substrate,
                hash_short
            ),
            _ => format!(
                "--- yaml\n\
                 title: {}\n\
                 file_name: {}\n\
                 file_location: {}\n\
                 status: Goo\n\
                 invariance_level: Tier 0\n\
                 logic_system: Pending Classification\n\
                 substrate: {}\n\
                 content_hash: \"{}\"\n\
                 ---\n\n",
                title,
                file_name,
                file_path.display(),
                substrate,
                hash_short
            ),
        };

        let stamped = format!("{}{}", header_text, content);
        fs::write(file_path, stamped).map_err(|e| format!("Cannot write: {}", e))?;

        Ok(true)
    }

    /// Stamp ALL files missing headers. Returns count of files stamped.
    pub fn stamp_all(&self) -> Result<usize, String> {
        let files = self.find_source_files(&self.kernel_root);
        let mut count = 0;
        for file_path in &files {
            if self.stamp_file(file_path)? {
                count += 1;
            }
        }
        Ok(count)
    }

    /// Verify all hashes. Returns list of tampered files.
    pub fn verify_integrity(&self) -> Result<Vec<HeaderReport>, String> {
        let audit = self.audit_headers()?;
        Ok(audit.files.into_iter().filter(|r| r.tampered).collect())
    }

    // ====================================================================
    // RULE PROPOSAL
    // ====================================================================

    /// Propose new rules based on detected patterns in the audit.
    fn propose_rules(&self, reports: &[HeaderReport]) -> Vec<ProposedRule> {
        let mut proposals = Vec::new();
        let mut missing_field_counts: HashMap<String, usize> = HashMap::new();

        for report in reports {
            for field in &report.missing_fields {
                *missing_field_counts.entry(field.clone()).or_insert(0) += 1;
            }
        }

        // If many files are missing the same field, propose a rule
        for (field, count) in &missing_field_counts {
            if *count >= 3 {
                proposals.push(ProposedRule {
                    pattern: format!("missing_{}", field),
                    occurrences: *count,
                    proposed_text: format!(
                        "RULE: All files must include the '{}' field in their Sovereign Header. \
                         {} files currently violate this requirement.",
                        field, count
                    ),
                    severity: if *count > 10 {
                        "HIGH".into()
                    } else {
                        "MEDIUM".into()
                    },
                });
            }
        }

        // Tamper detection rule
        let tamper_count = reports.iter().filter(|r| r.tampered).count();
        if tamper_count > 0 {
            proposals.push(ProposedRule {
                pattern: "content_hash_mismatch".into(),
                occurrences: tamper_count,
                proposed_text: format!(
                    "ALERT: {} file(s) have content that changed since last stamp. \
                     Content hashes no longer match. Investigate for unauthorized modifications.",
                    tamper_count
                ),
                severity: "CRITICAL".into(),
            });
        }

        proposals
    }

    // ====================================================================
    // MARKDOWN RENDERER
    // ====================================================================

    /// Render the header audit as markdown for UNS integration.
    pub fn render_markdown(result: &HeaderAuditResult) -> String {
        let mut md = String::with_capacity(4096);

        md.push_str("### Margarita — Header Integrity Report\n\n");

        let status = if result.tampered_files > 0 {
            "🔴 **TAMPER DETECTED**"
        } else if result.compliance_score >= 0.9 {
            "✅ Kernel headers healthy"
        } else {
            "⚠️ Header compliance issues detected"
        };
        md.push_str(&format!("{}\n\n", status));

        md.push_str("| Metric | Value |\n|--------|-------|\n");
        md.push_str(&format!(
            "| Total files scanned | {} |\n",
            result.total_files
        ));
        md.push_str(&format!(
            "| Compliant (RULE 001) | {} |\n",
            result.compliant_files
        ));
        md.push_str(&format!("| Missing header | {} |\n", result.missing_header));
        md.push_str(&format!(
            "| Incomplete header | {} |\n",
            result.incomplete_header
        ));
        md.push_str(&format!(
            "| **Tampered** | **{}** |\n",
            result.tampered_files
        ));
        md.push_str(&format!(
            "| Compliance score | **{:.1}%** |\n\n",
            result.compliance_score * 100.0
        ));

        // Show tampered files (CRITICAL)
        let tampered: Vec<&HeaderReport> = result.files.iter().filter(|r| r.tampered).collect();
        if !tampered.is_empty() {
            md.push_str("#### ⚠️ Tampered Files\n\n");
            md.push_str("| File | Stored Hash | Actual Hash |\n");
            md.push_str("|------|-------------|-------------|\n");
            for r in &tampered {
                md.push_str(&format!(
                    "| `{}` | {} | {} |\n",
                    r.file_path,
                    r.stored_hash.as_deref().unwrap_or("—"),
                    r.content_hash
                ));
            }
            md.push('\n');
        }

        // Show uncompliant files (top 15)
        let uncompliant: Vec<&HeaderReport> = result
            .files
            .iter()
            .filter(|r| !r.compliant)
            .take(15)
            .collect();
        if !uncompliant.is_empty() {
            md.push_str("#### Non-Compliant Files\n\n");
            md.push_str("| File | Header | Missing Fields |\n");
            md.push_str("|------|--------|----------------|\n");
            for r in &uncompliant {
                let status = if r.has_header { "✅" } else { "❌" };
                let fields = if r.missing_fields.is_empty() {
                    "—".to_string()
                } else {
                    r.missing_fields.join(", ")
                };
                md.push_str(&format!(
                    "| `{}` | {} | {} |\n",
                    r.file_path, status, fields
                ));
            }
            if result.missing_header + result.incomplete_header > 15 {
                md.push_str(&format!(
                    "| ... | | *{} more* |\n",
                    result.missing_header + result.incomplete_header - 15
                ));
            }
            md.push('\n');
        }

        // Proposed rules
        if !result.proposed_rules.is_empty() {
            md.push_str("#### Proposed Rules\n\n");
            for rule in &result.proposed_rules {
                md.push_str(&format!(
                    "- **[{}]** `{}` ({}×): {}\n",
                    rule.severity, rule.pattern, rule.occurrences, rule.proposed_text
                ));
            }
            md.push('\n');
        }

        md
    }

    // ====================================================================
    // UTILITY
    // ====================================================================

    fn find_source_files(&self, dir: &Path) -> Vec<PathBuf> {
        let mut files = Vec::new();
        self.find_source_files_recursive(dir, &mut files);
        files.sort();
        files
    }

    fn find_source_files_recursive(&self, dir: &Path, files: &mut Vec<PathBuf>) {
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.filter_map(|e| e.ok()) {
                let path = entry.path();
                let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");

                // Skip hidden dirs, target, node_modules, etc.
                if name.starts_with('.') || name == "target" || name == "node_modules" {
                    continue;
                }

                if path.is_dir() {
                    self.find_source_files_recursive(&path, files);
                } else if let Some(ext) = path.extension().and_then(|s| s.to_str()) {
                    if self.extensions.iter().any(|e| e == ext) {
                        files.push(path);
                    }
                }
            }
        }
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn test_split_header_body_rust() {
        let content = "// --- yaml\n// title: test\n// ---\nfn main() {}";
        let (header, body) = HeaderIntegrityEngine::split_header_body(content, "rs");
        assert!(header.is_some());
        assert!(body.contains("fn main"));
    }

    #[test]
    fn test_split_header_body_no_header() {
        let content = "fn main() {}";
        let (header, body) = HeaderIntegrityEngine::split_header_body(content, "rs");
        assert!(header.is_none());
        assert_eq!(body, content);
    }

    #[test]
    fn test_split_header_body_python() {
        let content = "\"\"\"\n--- yaml\ntitle: test\n---\n\"\"\"\nimport os";
        let (header, body) = HeaderIntegrityEngine::split_header_body(content, "py");
        assert!(header.is_some());
        assert!(body.contains("import os"));
    }

    #[test]
    fn test_split_header_body_markdown() {
        let content = "--- yaml\ntitle: test\n---\n# Hello";
        let (header, body) = HeaderIntegrityEngine::split_header_body(content, "md");
        assert!(header.is_some());
        assert!(body.contains("Hello"));
    }

    #[test]
    fn test_check_file_with_header() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("test.rs");
        let mut f = fs::File::create(&file).unwrap();
        writeln!(f, "// --- yaml").unwrap();
        writeln!(f, "// title: test").unwrap();
        writeln!(f, "// file_name: test.rs").unwrap();
        writeln!(f, "// file_location: /tmp/test.rs").unwrap();
        writeln!(f, "// status: Goo").unwrap();
        writeln!(f, "// invariance_level: Tier 0").unwrap();
        writeln!(f, "// logic_system: Test").unwrap();
        writeln!(f, "// substrate: Rust").unwrap();
        writeln!(f, "// ---").unwrap();
        writeln!(f, "fn main() {{}}").unwrap();

        let engine = HeaderIntegrityEngine::new(dir.path());
        let report = engine.check_file(&file).unwrap();
        assert!(report.has_header);
        assert!(report.compliant);
        assert!(report.missing_fields.is_empty());
        assert!(!report.content_hash.is_empty());
    }

    #[test]
    fn test_check_file_without_header() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("bare.rs");
        fs::write(&file, "fn main() {}").unwrap();

        let engine = HeaderIntegrityEngine::new(dir.path());
        let report = engine.check_file(&file).unwrap();
        assert!(!report.has_header);
        assert!(!report.compliant);
        assert_eq!(report.missing_fields.len(), REQUIRED_HEADER_FIELDS.len());
    }

    #[test]
    fn test_tamper_detection() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("tampered.rs");
        let mut f = fs::File::create(&file).unwrap();
        writeln!(f, "// --- yaml").unwrap();
        writeln!(f, "// title: tampered").unwrap();
        writeln!(f, "// file_name: tampered.rs").unwrap();
        writeln!(f, "// file_location: /tmp/tampered.rs").unwrap();
        writeln!(f, "// status: Goo").unwrap();
        writeln!(f, "// invariance_level: Tier 0").unwrap();
        writeln!(f, "// logic_system: Test").unwrap();
        writeln!(f, "// substrate: Rust").unwrap();
        writeln!(f, "// content_hash: \"deadbeef12345678\"").unwrap();
        writeln!(f, "// ---").unwrap();
        writeln!(f, "fn main() {{ /* this was changed! */ }}").unwrap();

        let engine = HeaderIntegrityEngine::new(dir.path());
        let report = engine.check_file(&file).unwrap();
        assert!(report.tampered);
        assert_eq!(report.stored_hash, Some("deadbeef12345678".to_string()));
    }

    #[test]
    fn test_stamp_file() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("unstamped.rs");
        fs::write(&file, "fn hello() {}\n").unwrap();

        let engine = HeaderIntegrityEngine::new(dir.path());
        let stamped = engine.stamp_file(&file).unwrap();
        assert!(stamped);

        // Re-read and check
        let content = fs::read_to_string(&file).unwrap();
        assert!(content.starts_with("// --- yaml"));
        assert!(content.contains("content_hash:"));
        assert!(content.contains("fn hello()"));

        // Should not stamp again
        let stamped_again = engine.stamp_file(&file).unwrap();
        assert!(!stamped_again);
    }

    #[test]
    fn test_render_markdown() {
        let result = HeaderAuditResult {
            total_files: 100,
            compliant_files: 85,
            missing_header: 10,
            incomplete_header: 5,
            tampered_files: 1,
            files: vec![],
            compliance_score: 0.85,
            proposed_rules: vec![ProposedRule {
                pattern: "missing_status".into(),
                occurrences: 5,
                proposed_text: "Add status field".into(),
                severity: "MEDIUM".into(),
            }],
        };
        let md = HeaderIntegrityEngine::render_markdown(&result);
        assert!(md.contains("Margarita"));
        assert!(md.contains("85.0%"));
        assert!(md.contains("missing_status"));
    }

    #[test]
    fn test_propose_rules_from_patterns() {
        let reports = vec![
            HeaderReport {
                file_path: "a.rs".into(),
                has_header: true,
                missing_fields: vec!["status".into()],
                content_hash: "abc".into(),
                stored_hash: None,
                hash_valid: false,
                compliant: false,
                tampered: false,
            },
            HeaderReport {
                file_path: "b.rs".into(),
                has_header: true,
                missing_fields: vec!["status".into()],
                content_hash: "def".into(),
                stored_hash: None,
                hash_valid: false,
                compliant: false,
                tampered: false,
            },
            HeaderReport {
                file_path: "c.rs".into(),
                has_header: true,
                missing_fields: vec!["status".into()],
                content_hash: "ghi".into(),
                stored_hash: None,
                hash_valid: false,
                compliant: false,
                tampered: false,
            },
        ];

        let engine = HeaderIntegrityEngine::new("/tmp");
        let rules = engine.propose_rules(&reports);
        assert!(!rules.is_empty());
        assert!(rules[0].pattern.contains("status"));
        assert!(rules[0].occurrences >= 3);
    }
}
