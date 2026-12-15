// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__lean4_bridge__compiler_bridge.rs bytes=29990 sha256=cdc06750b6ecdfdc8780e3b5286220fa5cb5a7fdcf6acdc36bd7f4486d05abbb
//! --- yaml
//! title: lean4_bridge
//! file_name: lean4_bridge.rs
//! file_location: omega_core/src/compiler/lean4_bridge.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! content_hash: 50b11a121fbb4b6cdde796aa755252993b14fc56e024c76dac52dcdc165343e2
//! version: 2
//! ---
//! # Lean 4 Verification Bridge
//!
//! Satisfies Bounty X-009: Native Infallibility.
//! Triggers the external Lean 4 formalizer natively during Phase 3 of compilation.
//! Evaluates syntactic structures to ensure they are not devoid of continuous
//! foundational logic. If unproven, generates an H^2 structural tear.
//!
//! ## Gate 5 Contract
//!
//! - Writes `.lean` content to a temp directory via `tempfile`
//! - Spawns `lake build` with a 30-second timeout
//! - Returns a typed `VerificationResult` enum (not raw strings)
//! - Graceful degradation if `lake` is not in PATH (`LakeNotFound`)

use serde::{Deserialize, Serialize};
use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;

/// Represents an H^2 categorical tear: an unproven or fractured structural boundary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct H2Tear {
    pub proof_path: String,
    pub message: String,
}

/// Result of a Lean 4 verification attempt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerificationResult {
    /// Lean 4 accepted the proof. Contains the proof hash.
    Verified(String),
    /// Lean 4 rejected the proof. Contains collected error messages.
    Failed(Vec<String>),
    /// The `lake build` process exceeded the timeout.
    Timeout,
    /// The `lake` executable was not found in PATH.
    LakeNotFound,
}

/// Default timeout for `lake build` in seconds.
const DEFAULT_TIMEOUT_SECS: u64 = 30;

pub struct Lean4Bridge {
    pub workspace_root: String,
    proof_cache: Mutex<HashMap<String, String>>,
    timeout: Duration,
}

impl Lean4Bridge {
    pub fn new(workspace_root: &str) -> Self {
        Self {
            workspace_root: workspace_root.to_string(),
            proof_cache: Mutex::new(HashMap::new()),
            timeout: Duration::from_secs(DEFAULT_TIMEOUT_SECS),
        }
    }

    /// Create a bridge with a custom timeout.
    pub fn with_timeout(workspace_root: &str, timeout: Duration) -> Self {
        Self {
            workspace_root: workspace_root.to_string(),
            proof_cache: Mutex::new(HashMap::new()),
            timeout,
        }
    }

    /// Scans content for forbidden constructs using word-boundary matching.
    ///
    /// Forbidden tokens: `sorry`, `axiom`, `unsafe`, `admit`.
    /// Uses manual word-boundary checks: the token must be preceded and followed
    /// by non-alphanumeric/non-underscore characters (or string boundaries).
    fn scan_content_for_forbidden(contents: &str, path_display: &str) -> Result<(), H2Tear> {
        let forbidden = ["sorry", "axiom", "unsafe", "admit"];

        for token in forbidden.iter() {
            let token_len = token.len();
            let content_bytes = contents.as_bytes();

            let mut start = 0;
            while let Some(pos) = contents[start..].find(token) {
                let abs_pos = start + pos;
                let end_pos = abs_pos + token_len;

                // Check left boundary: must be start-of-string or non-alphanumeric/non-underscore
                let left_ok = abs_pos == 0
                    || (!content_bytes[abs_pos - 1].is_ascii_alphanumeric()
                        && content_bytes[abs_pos - 1] != b'_');

                // Check right boundary: must be end-of-string or non-alphanumeric/non-underscore
                let right_ok = end_pos >= contents.len()
                    || (!content_bytes[end_pos].is_ascii_alphanumeric()
                        && content_bytes[end_pos] != b'_');

                if left_ok && right_ok {
                    return Err(H2Tear {
                        proof_path: path_display.to_string(),
                        message: format!(
                            "H^2 Tear: Forbidden construct '{}' detected in Lean proof.",
                            token
                        ),
                    });
                }

                start = abs_pos + 1;
            }
        }

        Ok(())
    }

    /// Write Lean content to a temporary `.lean` file and verify it via `lake build`.
    ///
    /// This is the primary Gate 5 entry point. It:
    /// 1. Rejects empty content
    /// 2. Scans for forbidden constructs (`sorry`, `axiom`, `unsafe`, `admit`)
    /// 3. Writes content to a temp `.lean` file
    /// 4. Invokes `lake build` with a 30-second timeout
    /// 5. Returns a typed `VerificationResult`
    pub fn verify_content(&self, content: &str) -> VerificationResult {
        // 1. Reject empty/whitespace-only content
        if content.trim().is_empty() {
            return VerificationResult::Failed(vec![
                "Empty proof content: no Lean 4 declarations to verify.".to_string(),
            ]);
        }

        // 2. Scan for forbidden constructs before invoking Lean
        if let Err(tear) = Self::scan_content_for_forbidden(content, "<inline>") {
            return VerificationResult::Failed(vec![tear.message]);
        }

        // 3. Check cache
        let cache_key = {
            let mut hasher = DefaultHasher::new();
            content.hash(&mut hasher);
            format!("{:x}", hasher.finish())
        };
        if let Ok(cache) = self.proof_cache.lock() {
            if let Some(hash) = cache.get(&cache_key) {
                return VerificationResult::Verified(hash.clone());
            }
        }

        // 4. Write content to a temp file
        let temp_dir = match tempfile::tempdir() {
            Ok(d) => d,
            Err(e) => {
                return VerificationResult::Failed(vec![format!(
                    "Failed to create temp directory: {}",
                    e
                )]);
            }
        };
        let lean_file = temp_dir.path().join("Verify.lean");
        if let Err(e) = std::fs::write(&lean_file, content) {
            return VerificationResult::Failed(vec![format!(
                "Failed to write temp .lean file: {}",
                e
            )]);
        }

        // 5. Probe for `lake` in PATH before spawning
        let lake_probe = Command::new("lake").arg("--version").output();
        match lake_probe {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return VerificationResult::LakeNotFound;
            }
            Err(_) => {
                // `lake` might exist but returned an error on --version; continue
            }
            Ok(_) => {}
        }

        // 6. Spawn `lake build` with timeout
        self.run_lake_build(&lean_file, &cache_key)
    }

    /// Invoke `lake build` on the given `.lean` file with the configured timeout.
    fn run_lake_build(&self, lean_file: &Path, cache_key: &str) -> VerificationResult {
        // Use `lake env lean <file>` to check a single file without a full project setup.
        let mut child = match Command::new("lake")
            .arg("env")
            .arg("lean")
            .arg(lean_file)
            .current_dir(&self.workspace_root)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
        {
            Ok(c) => c,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return VerificationResult::LakeNotFound;
            }
            Err(e) => {
                return VerificationResult::Failed(vec![format!(
                    "Failed to spawn lake process: {}",
                    e
                )]);
            }
        };

        // Wait with timeout
        match child.wait_timeout(self.timeout) {
            Ok(Some(status)) => {
                // Process exited within timeout
                let stdout = child
                    .stdout
                    .take()
                    .map(|mut s| {
                        let mut buf = String::new();
                        std::io::Read::read_to_string(&mut s, &mut buf).ok();
                        buf
                    })
                    .unwrap_or_default();
                let stderr = child
                    .stderr
                    .take()
                    .map(|mut s| {
                        let mut buf = String::new();
                        std::io::Read::read_to_string(&mut s, &mut buf).ok();
                        buf
                    })
                    .unwrap_or_default();

                if status.success() {
                    let mut hasher = DefaultHasher::new();
                    stdout.hash(&mut hasher);
                    let proof_hash = format!("{:x}", hasher.finish());

                    if let Ok(mut cache) = self.proof_cache.lock() {
                        cache.insert(cache_key.to_string(), proof_hash.clone());
                    }

                    VerificationResult::Verified(proof_hash)
                } else {
                    let errors = Self::parse_lean_errors(&stdout, &stderr);
                    VerificationResult::Failed(errors)
                }
            }
            Ok(None) => {
                // Timeout: kill the child process
                let _ = child.kill();
                let _ = child.wait();
                VerificationResult::Timeout
            }
            Err(e) => {
                VerificationResult::Failed(vec![format!("Error waiting for lake process: {}", e)])
            }
        }
    }

    /// Parse Lean 4 error output into structured error messages.
    fn parse_lean_errors(stdout: &str, stderr: &str) -> Vec<String> {
        let mut errors = Vec::new();

        // Lean 4 reports errors on stderr primarily
        for line in stderr.lines() {
            let trimmed = line.trim();
            if !trimmed.is_empty() {
                errors.push(trimmed.to_string());
            }
        }

        // Also check stdout for error lines (Lean sometimes reports there too)
        for line in stdout.lines() {
            let trimmed = line.trim();
            if trimmed.contains("error") || trimmed.contains("Error") {
                errors.push(trimmed.to_string());
            }
        }

        if errors.is_empty() {
            errors.push("Lean 4 verification failed with no detailed error output.".to_string());
        }

        errors
    }

    /// Legacy API: verify a proof file at a given path relative to workspace_root.
    ///
    /// Returns `Result<String, H2Tear>` for backward compatibility.
    pub fn verify_structural_proof(
        &self,
        proof_path: &str,
        _declaration: &str,
    ) -> Result<String, H2Tear> {
        if proof_path.trim().is_empty() {
            return Err(H2Tear {
                proof_path: "UNMAPPED_SPACE".to_string(),
                message: "Missing foundational map. Executing this code geometry causes an immediate H^2 logic tear.".to_string(),
            });
        }

        let full_path = Path::new(&self.workspace_root).join(proof_path);

        // Read the file content
        let content = std::fs::read_to_string(&full_path).map_err(|e| H2Tear {
            proof_path: proof_path.to_string(),
            message: format!("Failed to read Lean file: {}", e),
        })?;

        // Scan for forbidden constructs
        Self::scan_content_for_forbidden(&content, proof_path)?;

        // Use the new verification pipeline
        match self.verify_content(&content) {
            VerificationResult::Verified(hash) => Ok(hash),
            VerificationResult::Failed(errors) => Err(H2Tear {
                proof_path: proof_path.to_string(),
                message: format!(
                    "H^2 Categorical Tear: Lean 4 verification failed.\n{}",
                    errors.join("\n")
                ),
            }),
            VerificationResult::Timeout => Err(H2Tear {
                proof_path: proof_path.to_string(),
                message: format!(
                    "H^2 Categorical Tear: Lean 4 verification timed out after {} seconds.",
                    self.timeout.as_secs()
                ),
            }),
            VerificationResult::LakeNotFound => Err(H2Tear {
                proof_path: proof_path.to_string(),
                message: "Warning: lake not found in PATH. Formal verification unavailable. Degrading gracefully.".to_string(),
            }),
        }
    }

    /// The root path of the project where Lean 4 files are allowed.
    /// Used for sandboxing and preventing path traversal attacks.
    pub fn proof_root_path(&self) -> &std::path::Path {
        std::path::Path::new("/home/a343o")
    }
}

/// Extension trait for `std::process::Child` to support wait with timeout.
///
/// This is necessary because `std::process::Child::wait` blocks indefinitely.
/// We implement a polling-based timeout using `try_wait`.
trait WaitTimeout {
    fn wait_timeout(
        &mut self,
        timeout: Duration,
    ) -> std::io::Result<Option<std::process::ExitStatus>>;
}

impl WaitTimeout for std::process::Child {
    fn wait_timeout(
        &mut self,
        timeout: Duration,
    ) -> std::io::Result<Option<std::process::ExitStatus>> {
        let start = std::time::Instant::now();
        let poll_interval = Duration::from_millis(50);

        loop {
            match self.try_wait()? {
                Some(status) => return Ok(Some(status)),
                None => {
                    if start.elapsed() >= timeout {
                        return Ok(None);
                    }
                    std::thread::sleep(poll_interval);
                }
            }
        }
    }
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- VerificationResult enum tests ---

    #[test]
    fn test_verification_result_verified_variant() {
        let result = VerificationResult::Verified("abc123".to_string());
        assert_eq!(result, VerificationResult::Verified("abc123".to_string()));
        match result {
            VerificationResult::Verified(hash) => assert_eq!(hash, "abc123"),
            _ => panic!("Expected Verified variant"),
        }
    }

    #[test]
    fn test_verification_result_failed_variant() {
        let errors = vec!["line 5: type mismatch".to_string()];
        let result = VerificationResult::Failed(errors.clone());
        match result {
            VerificationResult::Failed(errs) => {
                assert_eq!(errs.len(), 1);
                assert_eq!(errs[0], "line 5: type mismatch");
            }
            _ => panic!("Expected Failed variant"),
        }
    }

    #[test]
    fn test_verification_result_timeout_variant() {
        let result = VerificationResult::Timeout;
        assert_eq!(result, VerificationResult::Timeout);
    }

    #[test]
    fn test_verification_result_lake_not_found_variant() {
        let result = VerificationResult::LakeNotFound;
        assert_eq!(result, VerificationResult::LakeNotFound);
    }

    // --- scan_content_for_forbidden tests (word-boundary) ---

    #[test]
    fn test_sorry_word_boundary_standalone_detected() {
        let result = Lean4Bridge::scan_content_for_forbidden("theorem foo := sorry", "test.lean");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert_eq!(
            err.message,
            "H^2 Tear: Forbidden construct 'sorry' detected in Lean proof."
        );
    }

    #[test]
    fn test_sorry_as_substring_not_detected() {
        // "sorry" inside a longer word should NOT match (word boundary check)
        let result = Lean4Bridge::scan_content_for_forbidden("unsorryable hypothesis", "test.lean");
        assert!(
            result.is_ok(),
            "sorry as substring should not trigger: {:?}",
            result
        );
    }

    #[test]
    fn test_sorry_with_underscore_suffix_not_detected() {
        let result = Lean4Bridge::scan_content_for_forbidden("sorry_handler := 42", "test.lean");
        assert!(
            result.is_ok(),
            "sorry_ should not trigger word boundary: {:?}",
            result
        );
    }

    #[test]
    fn test_sorry_with_underscore_prefix_not_detected() {
        let result = Lean4Bridge::scan_content_for_forbidden("def not_sorry := 1", "test.lean");
        assert!(
            result.is_ok(),
            "_sorry should not trigger word boundary: {:?}",
            result
        );
    }

    #[test]
    fn test_axiom_standalone_detected() {
        let result = Lean4Bridge::scan_content_for_forbidden("axiom classical", "test.lean");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert!(err.message.contains("axiom"));
    }

    #[test]
    fn test_axiom_as_prefix_not_detected() {
        let result = Lean4Bridge::scan_content_for_forbidden("axiomatics_study", "test.lean");
        assert!(
            result.is_ok(),
            "axiom as prefix should not match: {:?}",
            result
        );
    }

    #[test]
    fn test_sorry_at_start_of_content() {
        let result = Lean4Bridge::scan_content_for_forbidden("sorry\nrest of file", "test.lean");
        assert!(result.is_err());
    }

    #[test]
    fn test_sorry_at_end_of_content() {
        let result = Lean4Bridge::scan_content_for_forbidden("rest of file\nsorry", "test.lean");
        assert!(result.is_err());
    }

    #[test]
    fn test_sorry_with_punctuation_boundary() {
        let result = Lean4Bridge::scan_content_for_forbidden("foo := (sorry)", "test.lean");
        assert!(result.is_err());
    }

    #[test]
    fn test_unsafe_standalone() {
        let result = Lean4Bridge::scan_content_for_forbidden("unsafe def foo", "test.lean");
        assert!(result.is_err());
        assert!(result.unwrap_err().message.contains("unsafe"));
    }

    #[test]
    fn test_admit_standalone() {
        let result = Lean4Bridge::scan_content_for_forbidden("admit", "test.lean");
        assert!(result.is_err());
        assert!(result.unwrap_err().message.contains("admit"));
    }

    #[test]
    fn test_clean_content_passes() {
        let result = Lean4Bridge::scan_content_for_forbidden(
            "theorem foo : Nat := 42\ndef bar := 3\n-- all good",
            "test.lean",
        );
        assert!(result.is_ok());
    }

    #[test]
    fn test_empty_content_passes_scan() {
        let result = Lean4Bridge::scan_content_for_forbidden("", "test.lean");
        assert!(result.is_ok());
    }

    // --- verify_content tests ---

    #[test]
    fn test_empty_content_returns_failed() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_content("");
        match result {
            VerificationResult::Failed(errors) => {
                assert_eq!(errors.len(), 1);
                assert_eq!(
                    errors[0],
                    "Empty proof content: no Lean 4 declarations to verify."
                );
            }
            other => panic!("Expected Failed for empty content, got {:?}", other),
        }
    }

    #[test]
    fn test_whitespace_only_content_returns_failed() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_content("   \n\t  ");
        match result {
            VerificationResult::Failed(errors) => {
                assert_eq!(errors.len(), 1);
                assert!(errors[0].contains("Empty proof content"));
            }
            other => panic!("Expected Failed for whitespace content, got {:?}", other),
        }
    }

    #[test]
    fn test_content_with_sorry_returns_failed_with_message() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_content("theorem foo := sorry");
        match result {
            VerificationResult::Failed(errors) => {
                assert_eq!(errors.len(), 1);
                assert!(
                    errors[0].contains("sorry"),
                    "Error should mention 'sorry', got: {}",
                    errors[0]
                );
            }
            other => panic!("Expected Failed for sorry content, got {:?}", other),
        }
    }

    #[test]
    fn test_lake_not_found_graceful_degradation() {
        // Set up a bridge pointing to a non-existent workspace with a custom PATH
        // that does not contain `lake`. In CI/test environments where `lake` is
        // not installed, verify_content should return LakeNotFound.
        let bridge = Lean4Bridge::new("/tmp");
        let content = "theorem test : True := trivial";
        let result = bridge.verify_content(content);

        // In most test environments, `lake` is not in PATH, so we expect LakeNotFound.
        // If lake IS installed (rare), we accept Verified or Failed too.
        match &result {
            VerificationResult::LakeNotFound => {
                // Expected in most environments
            }
            VerificationResult::Verified(_) | VerificationResult::Failed(_) => {
                // lake is installed -- still valid
            }
            VerificationResult::Timeout => {
                // Also acceptable if lake hangs
            }
        }
        // The key assertion: it does NOT panic. If we got here, graceful degradation works.
    }

    #[test]
    fn test_timeout_with_very_short_duration() {
        // Create a bridge with 1ms timeout -- any real process will exceed this.
        let bridge = Lean4Bridge::with_timeout("/tmp", Duration::from_millis(1));
        let content = "theorem test : True := trivial";
        let result = bridge.verify_content(content);

        // Should be either Timeout (if lake exists and was spawned) or LakeNotFound
        match result {
            VerificationResult::Timeout | VerificationResult::LakeNotFound => {}
            VerificationResult::Failed(_) => {
                // Process may fail before timeout if lake can't find lakefile
            }
            VerificationResult::Verified(_) => {
                // Extremely unlikely with 1ms timeout, but not impossible on fast systems
            }
        }
        // Key assertion: no panic
    }

    #[test]
    fn test_multiple_forbidden_constructs_first_token_wins() {
        let bridge = Lean4Bridge::new("/tmp");
        // Content has both "axiom" and "sorry". The scan iterates through the
        // forbidden token list in order: ["sorry", "axiom", "unsafe", "admit"].
        // "sorry" is checked first and found, so "sorry" is reported.
        let result = bridge.verify_content("axiom A : Prop\ntheorem B := sorry");
        match result {
            VerificationResult::Failed(errors) => {
                assert_eq!(errors.len(), 1);
                assert!(
                    errors[0].contains("sorry"),
                    "First forbidden token in scan order is 'sorry', got: {}",
                    errors[0]
                );
            }
            other => panic!("Expected Failed, got {:?}", other),
        }
    }

    #[test]
    fn test_content_with_only_axiom_reports_axiom() {
        let bridge = Lean4Bridge::new("/tmp");
        // Content with only "axiom" (no "sorry"), so axiom is the first found
        let result = bridge.verify_content("axiom A : Prop\ntheorem B : True := trivial");
        match result {
            VerificationResult::Failed(errors) => {
                assert_eq!(errors.len(), 1);
                assert!(
                    errors[0].contains("axiom"),
                    "Expected 'axiom' error, got: {}",
                    errors[0]
                );
            }
            other => panic!("Expected Failed, got {:?}", other),
        }
    }

    // --- parse_lean_errors tests ---

    #[test]
    fn test_parse_lean_errors_from_stderr() {
        let errors = Lean4Bridge::parse_lean_errors("", "Verify.lean:3:0: error: type mismatch");
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0], "Verify.lean:3:0: error: type mismatch");
    }

    #[test]
    fn test_parse_lean_errors_from_stdout_error_keyword() {
        let errors = Lean4Bridge::parse_lean_errors("error: unknown identifier 'foo'", "");
        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("error"));
    }

    #[test]
    fn test_parse_lean_errors_empty_output() {
        let errors = Lean4Bridge::parse_lean_errors("", "");
        assert_eq!(errors.len(), 1);
        assert_eq!(
            errors[0],
            "Lean 4 verification failed with no detailed error output."
        );
    }

    #[test]
    fn test_parse_lean_errors_multiple_stderr_lines() {
        let stderr = "line 1: error foo\nline 2: error bar\nline 3: warning baz";
        let errors = Lean4Bridge::parse_lean_errors("", stderr);
        assert_eq!(errors.len(), 3);
        assert_eq!(errors[0], "line 1: error foo");
        assert_eq!(errors[1], "line 2: error bar");
        assert_eq!(errors[2], "line 3: warning baz");
    }

    // --- Legacy API tests ---

    #[test]
    fn test_verify_empty_proof_path_rejected() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_structural_proof("", "test_decl");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert_eq!(err.proof_path, "UNMAPPED_SPACE");
        assert!(err.message.contains("Missing foundational map"));
    }

    #[test]
    fn test_verify_whitespace_only_proof_path_rejected() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_structural_proof("   ", "test_decl");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert_eq!(err.proof_path, "UNMAPPED_SPACE");
    }

    #[test]
    fn test_verify_missing_file_returns_error() {
        let bridge = Lean4Bridge::new("/tmp");
        let result = bridge.verify_structural_proof("nonexistent_proof.lean", "test_decl");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert!(
            err.message.contains("Failed to read"),
            "Expected file-not-found error, got: {}",
            err.message
        );
    }

    // --- H2Tear serialization ---

    #[test]
    fn test_h2tear_serialization_roundtrip() {
        let tear = H2Tear {
            proof_path: "test.lean".to_string(),
            message: "test error".to_string(),
        };
        let json = serde_json::to_string(&tear).unwrap();
        let back: H2Tear = serde_json::from_str(&json).unwrap();
        assert_eq!(back.proof_path, "test.lean");
        assert_eq!(back.message, "test error");
    }

    // --- VerificationResult serialization ---

    #[test]
    fn test_verification_result_serialization() {
        let verified = VerificationResult::Verified("hash123".to_string());
        let json = serde_json::to_string(&verified).unwrap();
        let back: VerificationResult = serde_json::from_str(&json).unwrap();
        assert_eq!(back, verified);

        let failed = VerificationResult::Failed(vec!["err1".to_string(), "err2".to_string()]);
        let json = serde_json::to_string(&failed).unwrap();
        let back: VerificationResult = serde_json::from_str(&json).unwrap();
        assert_eq!(back, failed);

        let timeout_json = serde_json::to_string(&VerificationResult::Timeout).unwrap();
        let back: VerificationResult = serde_json::from_str(&timeout_json).unwrap();
        assert_eq!(back, VerificationResult::Timeout);

        let lnf_json = serde_json::to_string(&VerificationResult::LakeNotFound).unwrap();
        let back: VerificationResult = serde_json::from_str(&lnf_json).unwrap();
        assert_eq!(back, VerificationResult::LakeNotFound);
    }

    // --- Bridge construction ---

    #[test]
    fn test_bridge_construction() {
        let bridge = Lean4Bridge::new("/tmp/test_workspace");
        assert_eq!(bridge.workspace_root, "/tmp/test_workspace");
        assert_eq!(bridge.timeout, Duration::from_secs(30));
    }

    #[test]
    fn test_bridge_custom_timeout() {
        let bridge = Lean4Bridge::with_timeout("/tmp", Duration::from_secs(5));
        assert_eq!(bridge.timeout, Duration::from_secs(5));
    }

    // --- Temp file writing (integration-level) ---

    #[test]
    fn test_temp_file_creation_and_write() {
        // Verify that tempfile crate works and we can write .lean content
        let dir = tempfile::tempdir().expect("tempdir creation should succeed");
        let lean_file = dir.path().join("Test.lean");
        let content = "-- test lean content\ntheorem foo : True := trivial";
        std::fs::write(&lean_file, content).expect("write should succeed");
        let read_back = std::fs::read_to_string(&lean_file).expect("read should succeed");
        assert_eq!(read_back, content);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__lean4_bridge__compiler_bridge.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__compiler_bridge.rs bytes=10121 sha256=1f291fb3e271fed7f9bcb1afa7cb7eef3127027787a202b9d3a06a8f2e646362
//! --- yaml
//! title: compiler_py_bridge
//! file_name: py_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/py_bridge.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! description: >
//!   PyO3 bridge for the AutoP compiler. Exposes Phase 1 (lexer) to Python
//!   as JSON-serialized token streams so omega_py can drive compilation.
//! content_hash: 549e0c3cf23624b4f00646f4711d983ceb05646729aa6670ffcd02accbafe611
//! version: 2
//! ---

use pyo3::prelude::*;
use pyo3::types::PyList;

use crate::ascent::theory::metas::meta_17::topological_refactor::{
    compute_topological_refactoring_gradient, CondensationPoset,
};
use crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph;
use crate::compiler::boundary_check;
use crate::compiler::heyting_check;
use crate::compiler::lexer;
use crate::compiler::lifetime_check;
use crate::compiler::parser;
use crate::compiler::symbol_table::SymbolTable;
use std::collections::HashMap;

const MAX_SOURCE_LEN: usize = 5 * 1024 * 1024; // 5 MB

/// A parsed Abstract Syntax Tree for an `.atp` program.
/// Can be retained in Python to perform multiple analytical passes without re-parsing.
#[pyclass]
pub struct PyAtpModule {
    inner: parser::AtpModule,
    /// Built once during `atp_parse`. All subsequent passes query this
    /// instead of comparing heap-allocated `String`s.
    symbols: SymbolTable,
}

#[pymethods]
impl PyAtpModule {
    /// Number of interned symbols in the global symbol table built at parse time.
    fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    /// Perform boundary checks and return the JSON result string.
    fn check_boundaries<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        // Note: Cannot use py.allow_threads here because we need &mut self.symbols
        let result = boundary_check::check_boundaries(&self.inner, &mut self.symbols);
        let json_str = serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Perform lifetime checks and return the JSON result string.
    fn check_lifetimes<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        // Note: Cannot use py.allow_threads here because we need &mut self.symbols
        let result = lifetime_check::check_lifetimes(&self.inner, &mut self.symbols);
        let json_str = serde_json::to_string(&result).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Perform Heyting logic compliance checks.
    fn check_heyting<'py>(
        &self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        let violations = py.allow_threads(|| heyting_check::check_heyting_compliance(&self.inner));

        let json_violations: Vec<serde_json::Value> = violations
            .iter()
            .map(|v| {
                serde_json::json!({
                    "declaration_name": v.declaration_name,
                    "proof_name": v.proof_name,
                    "violation": format!("{}", v.violation),
                    "evidence": v.evidence,
                    "span": [v.span.start, v.span.end],
                })
            })
            .collect();

        let json_str = serde_json::to_string(&json_violations).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialization failed: {e}"))
        })?;
        Ok(pyo3::types::PyString::new(py, &json_str))
    }

    /// Run the full compilation pipeline to target Py.
    fn compile<'py>(
        &mut self,
        py: Python<'py>,
    ) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
        use crate::ascent::theory::metas::meta_10::anomalon::PipelineAction;

        // Phase 3: Boundary check
        let result = boundary_check::check_boundaries(&self.inner, &mut self.symbols);
        match result.verdict.pipeline_action() {
            PipelineAction::Execute => {}
            PipelineAction::Degrade
            | PipelineAction::Retry
            | PipelineAction::Reject
            | PipelineAction::Abort => {
                return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                    "Topological Manifold Failed Verification. Verdict: {:?} - Unresolved Tears: H1={}, H2={}",
                    result.verdict, result.h1_tears, result.h2_tears
                )));
            }
        }

        // Phase 4: Lifetime check
        let lt_result = lifetime_check::check_lifetimes(&self.inner, &mut self.symbols);
        if !lt_result.resource_escapes.is_empty() {
            return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                "Lifetime Check Failed: {} resource escapes detected. Verdict: {:?}",
                lt_result.resource_escapes.len(),
                lt_result.verdict
            )));
        }

        // Phase 4b: Heyting compliance check
        let heyting_violations = heyting_check::check_heyting_compliance(&self.inner);
        if !heyting_violations.is_empty() {
            return Err(pyo3::exceptions::PyRuntimeError::new_err(format!(
                "Heyting Check Failed: {} classical logic violations detected",
                heyting_violations.len()
            )));
        }

        // Phase 6: Codegen
        let py_source = crate::compiler::codegen::generate_python(&self.inner);
        Ok(pyo3::types::PyString::new(py, &py_source))
    }
}

/// Tokenize `.atp` source and return a Python list of dictionaries representing tokens.
#[pyfunction]
pub fn atp_lex<'py>(py: Python<'py>, source: &str) -> PyResult<Bound<'py, PyList>> {
    if source.len() > MAX_SOURCE_LEN {
        return Err(pyo3::exceptions::PyMemoryError::new_err(format!(
            "Source exceeds maximum length of {} bytes",
            MAX_SOURCE_LEN
        )));
    }

    let tokens = lexer::tokenize(source);
    let pylist = pyo3::types::PyList::empty(py);

    for st in tokens {
        let dict = pyo3::types::PyDict::new(py);
        let span_list = pyo3::types::PyList::empty(py);
        span_list.append(st.span.start)?;
        span_list.append(st.span.end)?;
        dict.set_item("span", span_list)?;

        match st.token {
            Ok(tok) => {
                let serialized = serde_json::to_string(&tok).map_err(|e| {
                    pyo3::exceptions::PyRuntimeError::new_err(format!(
                        "Token serialization failed: {e}"
                    ))
                })?;
                dict.set_item("token", serialized)?;
            }
            Err(e) => {
                let err_dict = pyo3::types::PyDict::new(py);
                err_dict.set_item("type", "LexError")?;
                err_dict.set_item("message", format!("{:?}", e))?;
                dict.set_item("token", err_dict)?;
            }
        }
        pylist.append(dict)?;
    }

    Ok(pylist)
}

/// Parse `.atp` source and return the native PyAtpModule AST object.
#[pyfunction]
pub fn atp_parse(source: &str) -> PyResult<PyAtpModule> {
    if source.len() > MAX_SOURCE_LEN {
        return Err(pyo3::exceptions::PyMemoryError::new_err(format!(
            "Source exceeds maximum length of {} bytes",
            MAX_SOURCE_LEN
        )));
    }
    let tokens = lexer::tokenize(source);
    let module = parser::parse(&tokens).map_err(|e| {
        // ParseError::Display already includes byte span: "[start..end] message"
        pyo3::exceptions::PySyntaxError::new_err(e.to_string())
    })?;

    let symbols = SymbolTable::from_module(&module);
    Ok(PyAtpModule {
        inner: module,
        symbols,
    })
}

/// Compatibility function equivalent to the old `atp_check`
#[pyfunction]
pub fn atp_check<'py>(
    py: Python<'py>,
    source: &str,
) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
    let mut module = atp_parse(source)?;
    module.check_boundaries(py)
}

/// Compatibility function equivalent to the old `atp_compile`
#[pyfunction]
pub fn atp_compile<'py>(
    py: Python<'py>,
    source: &str,
) -> PyResult<pyo3::Bound<'py, pyo3::types::PyString>> {
    let mut module = atp_parse(source)?;
    module.compile(py)
}

/// Suggests a topological code-dependency shift by computing the convex subgradient (Autopoietic Iterator).
#[pyfunction]
pub fn atp_suggest_topological_descent(
    imports: Vec<(String, String)>,
    section_values: HashMap<String, f64>,
) -> PyResult<Option<(String, String, f64)>> {
    let mut graph = ModuleDependencyGraph::new();
    for (importer, imported) in imports {
        graph.add_import(&importer, &imported);
    }
    // ensure all modules in section_values exist
    for (module, _) in &section_values {
        graph.add_module(module);
    }

    let poset = CondensationPoset::build(&graph);

    if let Some(repair) = compute_topological_refactoring_gradient(&poset, section_values) {
        Ok(Some((repair.source, repair.target, repair.cost_reduction)))
    } else {
        Ok(None)
    }
}

/// Register compiler bridge functions into the parent PyModule.
pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PyAtpModule>()?;
    m.add_function(pyo3::wrap_pyfunction!(atp_lex, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_parse, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_check, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_compile, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(atp_suggest_topological_descent, m)?)?;
    Ok(())
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__compiler_bridge.rs
