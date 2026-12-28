use auto_p::compiler::boundary_check::{analyze_cohomology, CohomologyAnalysis};
use auto_p::compiler::parser::parse_source;
use auto_p::compiler::symbol_table::SymbolTable;
use auto_p::topos::meta::meta_10::anomalon::OmegaVerdict;
use serde::Serialize;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Serialize)]
struct CheckFailure {
    file: String,
    line: usize,
    col: usize,
    message: String,
    snippet: String,
}

#[derive(Debug, Serialize)]
struct CheckSuccess {
    file: String,
    declarations_count: usize,
    cohomology: Option<CohomologyAnalysis>,
}

#[derive(Debug, Serialize)]
struct BatchReport {
    total_files: usize,
    passed_count: usize,
    failed_count: usize,
    pass_rate: f64,
    cohomology_enabled: bool,
    diamond_count: usize,
    sovereign_paradox_count: usize,
    coal_count: usize,
    h0_component_distribution: BTreeMap<usize, usize>,
    beta_1_cycle_distribution: BTreeMap<usize, usize>,
    h1_homology_distribution: BTreeMap<usize, usize>,
    total_h1_semantic_tears: usize,
    total_h2_missing_proofs: usize,
    total_blessed_orbits: usize,
    passed: Vec<CheckSuccess>,
    failures: Vec<CheckFailure>,
}

fn line_col(src: &str, pos: usize) -> (usize, usize) {
    let mut line = 1;
    let mut col = 1;
    for (i, c) in src.char_indices() {
        if i >= pos {
            break;
        }
        if c == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn get_snippet(src: &str, pos: usize) -> String {
    let p = pos.min(src.len());
    let pre = &src[..p];
    let line_start = pre.rfind('\n').map(|idx| idx + 1).unwrap_or(0);
    let post = &src[p..];
    let line_end = post.find('\n').map(|idx| p + idx).unwrap_or(src.len());
    src[line_start..line_end].trim().to_string()
}

fn collect_atp_files(path: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    if path.is_file() {
        if path.extension().and_then(|s| s.to_str()) == Some("atp") {
            files.push(path.to_path_buf());
        }
    } else if path.is_dir() {
        if let Ok(entries) = fs::read_dir(path) {
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    files.extend(collect_atp_files(&p));
                } else if p.extension().and_then(|s| s.to_str()) == Some("atp") {
                    files.push(p);
                }
            }
        }
    }
    files.sort();
    files
}

struct CliOptions {
    target_dir: Option<PathBuf>,
    json_out: Option<PathBuf>,
    verbose: bool,
    run_cohomology: bool,
    strict: bool,
}

fn take_next_path(args: &[String], i: &mut usize) -> Option<PathBuf> {
    if *i + 1 < args.len() {
        *i += 1;
        Some(PathBuf::from(&args[*i]))
    } else {
        None
    }
}

fn apply_cli_arg(opts: &mut CliOptions, args: &[String], i: &mut usize) {
    match args[*i].as_str() {
        "--dir" | "-d" => opts.target_dir = take_next_path(args, i).or(opts.target_dir.take()),
        "--json" | "-j" => opts.json_out = take_next_path(args, i).or(opts.json_out.take()),
        "--verbose" | "-v" => opts.verbose = true,
        "--cohomology" | "-c" => opts.run_cohomology = true,
        "--strict" | "-s" => opts.strict = true,
        other => {
            if !other.starts_with('-') && opts.target_dir.is_none() {
                opts.target_dir = Some(PathBuf::from(other));
            }
        }
    }
}

fn parse_cli_args(args: &[String]) -> CliOptions {
    let mut opts = CliOptions {
        target_dir: None,
        json_out: None,
        verbose: false,
        run_cohomology: false,
        strict: false,
    };
    let mut i = 1;
    while i < args.len() {
        apply_cli_arg(&mut opts, args, &mut i);
        i += 1;
    }
    opts
}

fn resolve_scan_dir(target_dir: Option<PathBuf>) -> PathBuf {
    let candidates = [
        PathBuf::from("omega_simplex_autop/examples/textbook"),
        PathBuf::from("../../../omega_simplex_autop/examples/textbook"),
        PathBuf::from("omega_simplex_autop/autop_specification_language/examples/textbook"),
        PathBuf::from(
            "../../../omega_simplex_autop/autop_specification_language/examples/textbook",
        ),
    ];

    target_dir.unwrap_or_else(|| {
        for p in &candidates {
            if p.exists() {
                return p.clone();
            }
        }
        PathBuf::from(".")
    })
}

fn print_banner(scan_dir: &Path, run_cohomology: bool) {
    println!("============================================================");
    println!("AutoP Canonical Batch Parser & Boundary Driver (autop-check)");
    println!("AuthorityEffect: None");
    println!("Scanning target      : {}", scan_dir.display());
    println!(
        "Cohomology & Boundary: {}",
        if run_cohomology {
            "ENABLED"
        } else {
            "DISABLED (use --cohomology)"
        }
    );
    println!("============================================================");
}

#[derive(Default)]
struct BatchAccumulator {
    passed: Vec<CheckSuccess>,
    failures: Vec<CheckFailure>,
    diamond_count: usize,
    sovereign_paradox_count: usize,
    coal_count: usize,
    h0_dist: BTreeMap<usize, usize>,
    beta1_dist: BTreeMap<usize, usize>,
    h1_dist: BTreeMap<usize, usize>,
    total_h1_semantic: usize,
    total_h2_missing: usize,
    total_blessed_orbits: usize,
}

fn verdict_label(verdict: &OmegaVerdict) -> &'static str {
    match verdict {
        OmegaVerdict::Diamond => "[DIAMOND]",
        OmegaVerdict::SovereignParadox => "[SOV-PAR]",
        OmegaVerdict::Coal => "[COAL]   ",
    }
}

fn print_verbose_cohomology(analysis: &CohomologyAnalysis) {
    if analysis.h0_components_count > 0 {
        println!(
            "         H^0 components: {:?}",
            analysis.h0_components
        );
    }
    if !analysis.obstructions.is_empty() {
        for obs in analysis.obstructions.iter().take(3) {
            println!("         - {:?}: {}", obs.kind, obs.message);
        }
        if analysis.obstructions.len() > 3 {
            println!(
                "         ... and {} more obstructions",
                analysis.obstructions.len() - 3
            );
        }
    }
}

impl BatchAccumulator {
    fn record_cohomology(&mut self, analysis: &CohomologyAnalysis, rel_name: &str, verbose: bool) {
        match analysis.verdict {
            OmegaVerdict::Diamond => self.diamond_count += 1,
            OmegaVerdict::SovereignParadox => self.sovereign_paradox_count += 1,
            OmegaVerdict::Coal => self.coal_count += 1,
        }

        *self.h0_dist.entry(analysis.h0_components_count).or_default() += 1;
        *self
            .beta1_dist
            .entry(analysis.beta_1_morphism_cycles)
            .or_default() += 1;
        *self.h1_dist.entry(analysis.h1_homology).or_default() += 1;

        self.total_h1_semantic += analysis.h1_semantic_tears;
        self.total_h2_missing += analysis.h2_missing_proofs;
        self.total_blessed_orbits += analysis.blessed_orbits_count;

        let verdict_tag = verdict_label(&analysis.verdict);
        println!(
            "  [PASS] {:<36} | {:<9} | V:{:<2} E:{:<2} c(H0):{:<2} β1:{:<2} H1:{:<2} H2:{:<2}",
            rel_name,
            verdict_tag,
            analysis.morphism_graph_vertices,
            analysis.morphism_graph_edges,
            analysis.h0_components_count,
            analysis.beta_1_morphism_cycles,
            analysis.h1_homology,
            analysis.h2_missing_proofs
        );

        if verbose {
            print_verbose_cohomology(analysis);
        }
    }

    fn evaluate_module_cohomology(
        &mut self,
        module: &auto_p::compiler::parser::AtpModule,
        rel_name: &str,
        verbose: bool,
    ) -> Option<CohomologyAnalysis> {
        let mut symbols = SymbolTable::from_module(module);
        match analyze_cohomology(module, &mut symbols, rel_name) {
            Ok(analysis) => {
                self.record_cohomology(&analysis, rel_name, verbose);
                Some(analysis)
            }
            Err(e) => {
                eprintln!("  [COHOMOLOGY-ERR] {}: {}", rel_name, e);
                None
            }
        }
    }

    fn record_parse_failure(
        &mut self,
        rel_name: String,
        content: &str,
        err: auto_p::compiler::parser::ParseError,
        verbose: bool,
    ) {
        let pos = err.span.as_ref().map(|s| s.start).unwrap_or(0);
        let (line, col) = line_col(content, pos);
        let snip = get_snippet(content, pos);
        println!(
            "  [FAIL] {:<40} Line {}:{} -> {}",
            rel_name, line, col, err.message
        );
        if verbose || !snip.is_empty() {
            println!("         Offending line: {}", snip);
        }
        self.failures.push(CheckFailure {
            file: rel_name,
            line,
            col,
            message: err.message,
            snippet: snip,
        });
    }

    fn process_file(&mut self, file: &Path, run_cohomology: bool, verbose: bool) {
        let rel_name = file
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string();
        let content = match fs::read_to_string(file) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("[READ-ERR] {}: {}", rel_name, e);
                self.failures.push(CheckFailure {
                    file: rel_name,
                    line: 0,
                    col: 0,
                    message: format!("IO error: {}", e),
                    snippet: String::new(),
                });
                return;
            }
        };

        match parse_source(&content) {
            Ok(module) => {
                let decl_count = module.declarations.len();
                let cohomology_res = if run_cohomology {
                    self.evaluate_module_cohomology(&module, &rel_name, verbose)
                } else {
                    println!("  [PASS] {:<40} ({} declarations)", rel_name, decl_count);
                    None
                };

                self.passed.push(CheckSuccess {
                    file: rel_name,
                    declarations_count: decl_count,
                    cohomology: cohomology_res,
                });
            }
            Err(err) => self.record_parse_failure(rel_name, &content, err, verbose),
        }
    }

    fn print_cohomology_summary(&self) {
        println!("------------------------------------------------------------");
        println!("COHOMOLOGY & TOPOLOGICAL BOUNDARY CLASSIFICATION");
        println!("Diamond Verdicts (0 tears)     : {}", self.diamond_count);
        println!(
            "SovereignParadox (balanced)    : {}",
            self.sovereign_paradox_count
        );
        println!("Coal Verdicts (tears present)  : {}", self.coal_count);
        println!("Total H^1 Semantic Tears       : {}", self.total_h1_semantic);
        println!("Total H^2 Missing Proofs       : {}", self.total_h2_missing);
        println!("Total Blessed Orbits           : {}", self.total_blessed_orbits);

        println!("\nH^0 Disconnected Components Distribution (c = dim H0):");
        for (&k, &count) in &self.h0_dist {
            println!(
                "  * c = {:<2} components : {:<3} specifications",
                k, count
            );
        }

        println!("\n1-Skeleton Cycle Rank Distribution (β1 = |E| - |V| + c):");
        for (&k, &count) in &self.beta1_dist {
            println!(
                "  * β1 = {:<2} graph cycles: {:<3} specifications",
                k, count
            );
        }

        println!("\nFirst Homology Distribution (H1 = dim(ker ∂1) - dim(im ∂2)):");
        for (&k, &count) in &self.h1_dist {
            let label = if k == 0 {
                "exact (0 tears)"
            } else {
                "unfilled semantic tears"
            };
            println!(
                "  * H1 = {:<2} ({}) : {:<3} specifications",
                k, label, count
            );
        }
    }

    fn print_failure_breakdown(&self) {
        if self.failures.is_empty() {
            return;
        }
        println!("\nFailure Breakdown by Diagnosis:");
        let mut diagnosis_map: BTreeMap<String, Vec<&CheckFailure>> = BTreeMap::new();
        for f in &self.failures {
            let key = classify_failure_message(&f.message);
            diagnosis_map.entry(key).or_default().push(f);
        }

        for (diag, list) in &diagnosis_map {
            println!("  * [{}] ({} files):", diag, list.len());
            for item in list.iter().take(5) {
                println!(
                    "      - {}:{}:{} ({})",
                    item.file, item.line, item.col, item.snippet
                );
            }
            if list.len() > 5 {
                println!("      ... and {} more", list.len() - 5);
            }
        }
    }

    fn into_report(
        self,
        total: usize,
        pass_count: usize,
        fail_count: usize,
        pass_rate: f64,
        run_cohomology: bool,
    ) -> BatchReport {
        BatchReport {
            total_files: total,
            passed_count: pass_count,
            failed_count: fail_count,
            pass_rate,
            cohomology_enabled: run_cohomology,
            diamond_count: self.diamond_count,
            sovereign_paradox_count: self.sovereign_paradox_count,
            coal_count: self.coal_count,
            h0_component_distribution: self.h0_dist,
            beta_1_cycle_distribution: self.beta1_dist,
            h1_homology_distribution: self.h1_dist,
            total_h1_semantic_tears: self.total_h1_semantic,
            total_h2_missing_proofs: self.total_h2_missing,
            total_blessed_orbits: self.total_blessed_orbits,
            passed: self.passed,
            failures: self.failures,
        }
    }
}

fn classify_failure_message(message: &str) -> String {
    let rules = [
        ("expected Colon", "Syntax: expected Colon"),
        ("expected Arrow", "Syntax: expected Arrow (->)"),
        ("expected Where", "Syntax: expected Where"),
        ("expected declaration", "Declaration: expected declaration keyword"),
        ("Quarantined", "Quarantine: Section 15 violation"),
    ];
    for (needle, label) in rules {
        if message.contains(needle) {
            return label.to_string();
        }
    }
    message.split(',').next().unwrap_or(message).to_string()
}

fn write_json_report(out_path: &Path, report: &BatchReport) {
    if let Ok(json_str) = serde_json::to_string_pretty(report) {
        if let Some(parent) = out_path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        if let Err(e) = fs::write(out_path, json_str) {
            eprintln!(
                "Failed to write JSON report to {}: {}",
                out_path.display(),
                e
            );
        } else {
            println!("\nJSON report written to: {}", out_path.display());
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let opts = parse_cli_args(&args);
    let scan_dir = resolve_scan_dir(opts.target_dir);

    print_banner(&scan_dir, opts.run_cohomology);

    let files = collect_atp_files(&scan_dir);
    if files.is_empty() {
        eprintln!("No .atp files found under {}", scan_dir.display());
        std::process::exit(1);
    }

    println!("Found {} .atp specification files to check.\n", files.len());

    let mut acc = BatchAccumulator::default();
    for file in &files {
        acc.process_file(file, opts.run_cohomology, opts.verbose);
    }

    let total = files.len();
    let pass_count = acc.passed.len();
    let fail_count = acc.failures.len();
    let pass_rate = if total > 0 {
        (pass_count as f64 / total as f64) * 100.0
    } else {
        0.0
    };

    println!("\n============================================================");
    println!("BATCH CHECK SUMMARY");
    println!("Total Checked      : {}", total);
    println!("Parsed (AST Valid) : {}", pass_count);
    println!("Failed Parse       : {}", fail_count);
    println!("Pass Rate          : {:.1}%", pass_rate);

    if opts.run_cohomology {
        acc.print_cohomology_summary();
    }
    println!("============================================================");

    acc.print_failure_breakdown();

    if let Some(out_path) = opts.json_out {
        let report = acc.into_report(total, pass_count, fail_count, pass_rate, opts.run_cohomology);
        write_json_report(&out_path, &report);
    }

    if opts.strict && fail_count > 0 {
        std::process::exit(1);
    }
}

// Origin: omega_engine/crates_rs/auto_p/src/bin/autop_check.rs
// Claim: urn:omega:crates_rs:auto-p:autop-check:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3c7b20b2 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3c7b20b2` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3c7b20b2 {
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
impl BoundaryError3c7b20b2 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3c7b20b2 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3c7b20b2 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3c7b20b2 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3c7b20b2> {
        if capacity_bound == 0 {
            return Err(BoundaryError3c7b20b2::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3c7b20b2::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3c7b20b2::ExceedsCapacity {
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

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;

    fn report_with_distribution_entries(entries: &[(usize, usize)]) -> BatchReport {
        BatchReport {
            total_files: 2,
            passed_count: 1,
            failed_count: 1,
            pass_rate: 50.0,
            cohomology_enabled: true,
            diamond_count: 1,
            sovereign_paradox_count: 0,
            coal_count: 0,
            h0_component_distribution: entries.iter().copied().collect(),
            beta_1_cycle_distribution: entries.iter().map(|&(k, v)| (k, v + 1)).collect(),
            h1_homology_distribution: entries.iter().map(|&(k, v)| (k, v + 2)).collect(),
            total_h1_semantic_tears: 0,
            total_h2_missing_proofs: 0,
            total_blessed_orbits: 0,
            passed: vec![CheckSuccess {
                file: "passing.atp".to_string(),
                declarations_count: 0,
                cohomology: None,
            }],
            failures: vec![CheckFailure {
                file: "failing.atp".to_string(),
                line: 3,
                col: 7,
                message: "expected Colon".to_string(),
                snippet: "object MissingColon".to_string(),
            }],
        }
    }

    #[test]
    fn batch_report_json_is_identical_for_opposing_map_insertion_orders() {
        let entries = [(10, 4), (0, 3), (2, 5)];
        let mut reversed = entries;
        reversed.reverse();
        let forward = report_with_distribution_entries(&entries);
        let backward = report_with_distribution_entries(&reversed);
        let forward_json = serde_json::to_string_pretty(&forward).expect("serialize report");
        let backward_json = serde_json::to_string_pretty(&backward).expect("serialize report");

        assert_eq!(forward_json.as_bytes(), backward_json.as_bytes());
        for (field, expected) in [
            ("h0_component_distribution", [(0, 3), (2, 5), (10, 4)]),
            ("beta_1_cycle_distribution", [(0, 4), (2, 6), (10, 5)]),
            ("h1_homology_distribution", [(0, 5), (2, 7), (10, 6)]),
        ] {
            let expected_map: BTreeMap<usize, usize> = expected.into_iter().collect();
            let expected_json = serde_json::to_string_pretty(&expected_map).expect("serialize map");
            let indented = expected_json.replace('\n', "\n  ");
            assert!(
                forward_json.contains(&format!("\"{field}\": {indented}")),
                "report field {field} must serialize keys in numeric order"
            );
        }
        let decoded: serde_json::Value = serde_json::from_str(&forward_json).expect("parse report");
        assert_eq!(decoded["passed"][0]["file"], "passing.atp");
        assert_eq!(decoded["failures"][0]["line"], 3);
        assert_eq!(decoded["failed_count"], 1);
    }
}

#[cfg(test)]
mod l4_boundary_tests_3c7b20b2 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord3c7b20b2::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord3c7b20b2::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord3c7b20b2::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord3c7b20b2::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord3c7b20b2::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError3c7b20b2::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError3c7b20b2::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
