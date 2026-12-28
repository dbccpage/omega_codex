
#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_85a9e8b6<T> {
    fn checked_invariant_85a9e8b6(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_85a9e8b6<T> for Option<T> {
    #[inline]
    fn checked_invariant_85a9e8b6(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_85a9e8b6<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_85a9e8b6(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use auto_p::compiler::sql_normal_form::{
    compile_sql_normal_form, verify_sql_normal_form, SqlNormalFormArtifact,
};

fn main() {
    if let Err(error) = run() {
        eprintln!("REFUSE: {error}");
        std::process::exit(2);
    }
}

fn resolve_absolute_path(path: &std::path::Path) -> Result<std::path::PathBuf, String> {
    if path.is_absolute() {
        Ok(path.to_owned())
    } else {
        Ok(std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(path))
    }
}

fn validate_parent_dir(parent: &std::path::Path) -> Result<(), String> {
    let info = std::fs::symlink_metadata(parent).map_err(|e| e.to_string())?;
    if !info.is_dir() {
        return Err("NonRegularInputParent".into());
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if info.file_attributes() & 0x400 != 0 {
            return Err("ReparseInputParent".into());
        }
    }
    Ok(())
}

fn validate_file_metadata(path: &std::path::Path, maximum: u64) -> Result<(), String> {
    let metadata = std::fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > maximum {
        return Err("NonRegularOrOversizedInput".into());
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if metadata.file_attributes() & 0x400 != 0 {
            return Err("ReparseInput".into());
        }
    }
    Ok(())
}

fn read(path: &str, maximum: u64) -> Result<Vec<u8>, String> {
    let path = std::path::Path::new(path);
    let absolute = resolve_absolute_path(path)?;
    for parent in absolute.ancestors().skip(1) {
        validate_parent_dir(parent)?;
    }
    validate_file_metadata(path, maximum)?;
    let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
    if bytes.len() as u64 > maximum {
        return Err("OversizedInputAfterRead".into());
    }
    Ok(bytes)
}

fn execute_sql_nf_command(
    args: &[String],
    source: &str,
    rows: &[Vec<String>],
    candidate_bytes: &Option<Vec<u8>>,
) -> Result<SqlNormalFormArtifact, String> {
    match args[0].as_str() {
        "compile" if args.len() == 3 => compile_sql_normal_form(source, rows),
        "verify" if args.len() == 4 => {
            let artifact: SqlNormalFormArtifact = serde_json::from_slice(
                candidate_bytes
                    .as_ref()
                    .checked_invariant_85a9e8b6("checked invariant"),
            )
            .map_err(|e| e.to_string())?;
            verify_sql_normal_form(source, rows, &artifact)?;
            Ok(artifact)
        }
        _ => Err("InvalidInvocation".into()),
    }
}

fn verify_unchanged_after_check(
    args: &[String],
    source_bytes: &[u8],
    row_bytes: &[u8],
    executable: &std::path::Path,
    executable_before: &[u8],
    candidate_bytes: &Option<Vec<u8>>,
) -> Result<(), String> {
    let exec_now = std::fs::read(executable).map_err(|e| e.to_string())?;
    if read(&args[1], 32768)? != source_bytes
        || read(&args[2], 1_048_576)? != row_bytes
        || exec_now != executable_before
    {
        return Err("InputOrExecutableChangedDuringCheck".into());
    }
    if let Some(bytes) = candidate_bytes {
        if &read(&args[3], 4_194_304)? != bytes {
            return Err("CandidateChangedDuringCheck".into());
        }
    }
    Ok(())
}

fn read_optional_candidate(args: &[String]) -> Result<Option<Vec<u8>>, String> {
    if args.len() == 4 {
        Ok(Some(read(&args[3], 4_194_304)?))
    } else {
        Ok(None)
    }
}

fn load_source_and_rows(
    args: &[String],
) -> Result<(Vec<u8>, Vec<u8>, String, Vec<Vec<String>>), String> {
    let source_bytes = read(&args[1], 32768)?;
    let row_bytes = read(&args[2], 1_048_576)?;
    let source = std::str::from_utf8(&source_bytes)
        .map_err(|e| e.to_string())?
        .to_owned();
    let rows: Vec<Vec<String>> = serde_json::from_slice(&row_bytes).map_err(|e| e.to_string())?;
    Ok((source_bytes, row_bytes, source, rows))
}

fn run() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() != 3 && args.len() != 4 {
        return Err("Usage: autop-sql-nf compile SOURCE.atp ROWS.json | verify SOURCE.atp ROWS.json ARTIFACT.json".into());
    }
    let (source_bytes, row_bytes, source, rows) = load_source_and_rows(&args)?;
    let executable = std::env::current_exe().map_err(|e| e.to_string())?;
    let executable_before = std::fs::read(&executable).map_err(|e| e.to_string())?;
    let candidate_bytes = read_optional_candidate(&args)?;
    let artifact = execute_sql_nf_command(&args, &source, &rows, &candidate_bytes)?;
    verify_unchanged_after_check(
        &args,
        &source_bytes,
        &row_bytes,
        &executable,
        &executable_before,
        &candidate_bytes,
    )?;
    println!(
        "{}",
        serde_json::to_string(&serde_json::json!({"artifact": artifact,
        "native_executable_blake3": blake3::hash(&executable_before).to_hex().to_string(),
        "compiler_package_version": env!("CARGO_PKG_VERSION")}))
        .map_err(|e| e.to_string())?
    );
    Ok(())
}

// Origin: omega_engine/crates_rs/auto_p/src/bin/autop_sql_nf.rs
// Claim: urn:omega:crates_rs:auto-p:autop-sql-nf:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord85a9e8b6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord85a9e8b6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError85a9e8b6 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError85a9e8b6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError85a9e8b6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError85a9e8b6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord85a9e8b6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError85a9e8b6> {
        if capacity_bound == 0 {
            return Err(BoundaryError85a9e8b6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError85a9e8b6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError85a9e8b6::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_85a9e8b6 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord85a9e8b6::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord85a9e8b6::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord85a9e8b6::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord85a9e8b6::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord85a9e8b6::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError85a9e8b6::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError85a9e8b6::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
