//! Zero-system-temp Lean statement-mutation suite for Milestone M3 (`FI-16`).
//!
//! Covers:
//! - `16` statement and definition mutations across Parts 1-5 of
//!   `lean4/Computation/SignedTensorCrossing.lean`, and
//! - `4` statement mutations across
//!   `atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean`.
//!
//! All temporary files are staged inside
//! a unique child of OMEGA_REFRAMING_SCRATCH or the local .lake/reframing-scratch
//! and removed via RAII `Drop`. When `OMEGA_TEST_LEAN_MUTATIONS=1` is set, an in-memory
//! `lean --server` LSP session elaborates each 100% unmodified, untruncated source (`version 1`
//! positive control) and then checks all `20 / 20` mutants in decreasing byte-offset order so
//! unchanged prefixes remain cached in RAM with zero proof elision (`1..cut_line` 100% unmodified
//! apart from `original.replacen(old, new, 1)`).

use checks_g09::lean_mutation::{gate_on, Compiled, Harness, Mutation};
use checks_g09::textscan::located_errors;
use codex_check_common::{repo_root, sha256_file};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

fn scratch_root() -> PathBuf {
    std::env::var_os("OMEGA_REFRAMING_SCRATCH").map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join(".lake/reframing-scratch"))
}

const CROSSING_SOURCE: &str = "lean4/Computation/SignedTensorCrossing.lean";
const CROSSING_MUTANT_FILE: &str = "SignedTensorCrossingMutant.lean";
const CROSSING_NAMESPACE: &str = "OmegaCodex.Computation.SignedTensorCrossing";
const CROSSING_TARGET: &str = "Computation.SignedTensorCrossing";

const REFRAMING_SOURCE: &str =
    "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean";
const REFRAMING_MUTANT_FILE: &str = "SignedTensorReframingMutant.lean";
const REFRAMING_NAMESPACE: &str = "FromU0ToComputation.SignedTensorReframing";
const REFRAMING_TARGET: &str = "FromU0ToComputation.SignedTensorReframing";

const CROSSING_HARNESS: Harness = Harness::new(CROSSING_SOURCE, CROSSING_MUTANT_FILE);
const REFRAMING_HARNESS: Harness = Harness::new(REFRAMING_SOURCE, REFRAMING_MUTANT_FILE);

static MUTANT_COUNTER: AtomicUsize = AtomicUsize::new(0);

struct ScratchMutantDir {
    path: PathBuf,
}

impl ScratchMutantDir {
    fn create() -> Self {
        let root = scratch_root();
        std::fs::create_dir_all(&root).expect("create scratch root");
        let idx = MUTANT_COUNTER.fetch_add(1, Ordering::SeqCst);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = root.join(format!(
            "omega_g09_mut_{}_{}_{}",
            std::process::id(),
            idx,
            nanos
        ));
        std::fs::create_dir(&dir).expect("create unique scratch mutant dir");
        Self { path: dir }
    }
}

impl Drop for ScratchMutantDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn resolve_lean_bin_dir() -> PathBuf {
    let has_tools = |dir: &Path| ["lean", "lake"].iter().all(|name|
        dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX)).is_file());
    if let Some(dir) = std::env::var_os("OMEGA_LEAN_BIN").map(PathBuf::from) {
        assert!(has_tools(&dir), "missing Lean or Lake in {}", dir.display());
        return dir;
    }
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .find(|dir| has_tools(dir))
        .expect("pinned Lean and Lake required on PATH or in OMEGA_LEAN_BIN")
}

fn prepended_path_env(lean_bin: &Path) -> std::ffi::OsString {
    let mut paths = vec![lean_bin.to_path_buf()];
    if let Some(existing) = std::env::var_os("PATH") {
        paths.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(paths).expect("join PATH")
}

fn ensure_prebuilt_olean(
    lean_bin: &Path,
    workspace_dir: &Path,
    lake_target: &str,
) {
    let status = Command::new(lean_bin.join("lake"))
        .args(["build", lake_target])
        .current_dir(workspace_dir)
        .env("PATH", prepended_path_env(lean_bin))
        .status()
        .expect("invoke lake build fallback");
    assert!(status.success(), "lake build {lake_target} failed");
}

fn file_uri(path: &Path) -> String {
    let raw = path.to_str().expect("LSP requires a Unicode path");
    let normalized = if cfg!(windows) { raw.replace('\\', "/") } else { raw.to_owned() };
    let mut uri = if normalized.starts_with("//") { String::from("file:") }
        else if normalized.starts_with('/') { String::from("file://") }
        else { String::from("file:///") };
    for byte in normalized.bytes() {
        if byte.is_ascii_alphanumeric() || b"/:-._~".contains(&byte) {
            uri.push(char::from(byte));
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}

struct LeanServerSession {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_req_id: i64,
}

impl LeanServerSession {
    fn start(lean_bin: &Path, workspace_dir: &Path) -> Self {
        let mut child = Command::new(lean_bin.join("lean"))
            .arg("--server")
            .current_dir(workspace_dir)
            .env("LEAN_PATH", workspace_dir.join(".lake/build/lib/lean"))
            .env("PATH", prepended_path_env(lean_bin))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn lean --server");
        let stdin = child.stdin.take().expect("lean --server stdin");
        let stdout = BufReader::new(child.stdout.take().expect("lean --server stdout"));
        let mut session = Self {
            child,
            stdin,
            stdout,
            next_req_id: 100,
        };
        let init_id = session.alloc_id();
        let root_uri = file_uri(workspace_dir);
        session.send_json(&json!({
            "jsonrpc": "2.0",
            "id": init_id,
            "method": "initialize",
            "params": {
                "processId": std::process::id(),
                "rootUri": root_uri,
                "capabilities": {}
            }
        }));
        loop {
            let msg = session.recv_json();
            if msg.get("id").and_then(Value::as_i64) == Some(init_id) && msg.get("method").is_none() {
                break;
            }
        }
        session.send_json(&json!({
            "jsonrpc": "2.0",
            "method": "initialized",
            "params": {}
        }));
        session
    }

    fn alloc_id(&mut self) -> i64 {
        let id = self.next_req_id;
        self.next_req_id += 1;
        id
    }

    fn send_json(&mut self, msg: &Value) {
        let body = serde_json::to_vec(msg).expect("serialize LSP JSON");
        let header = format!("Content-Length: {}\r\n\r\n", body.len());
        self.stdin
            .write_all(header.as_bytes())
            .expect("write LSP header");
        self.stdin.write_all(&body).expect("write LSP body");
        self.stdin.flush().expect("flush LSP stdin");
    }

    fn recv_json(&mut self) -> Value {
        let mut content_len: Option<usize> = None;
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line).expect("read LSP header line");
            assert!(n > 0, "lean --server closed stdout unexpectedly");
            let trimmed = line.trim();
            if trimmed.is_empty() {
                if content_len.is_some() {
                    break;
                }
                continue;
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    content_len = Some(v.trim().parse().expect("parse Content-Length"));
                }
            }
        }
        let len = content_len.expect("missing Content-Length header");
        let mut buf = vec![0u8; len];
        self.stdout.read_exact(&mut buf).expect("read LSP JSON body");
        serde_json::from_slice(&buf).expect("parse LSP JSON body")
    }

    fn wait_version_compiled(&mut self, uri: &str, mutant_file: &str, version: i64) -> Compiled {
        let req_id = self.alloc_id();
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "textDocument/waitForDiagnostics",
            "params": {
                "uri": uri,
                "version": version
            }
        }));
        let mut latest_diags = None;
        loop {
            let msg = self.recv_json();
            if msg.get("method").is_some() && msg.get("id").is_some() {
                let srv_id = msg["id"].clone();
                self.send_json(&json!({
                    "jsonrpc": "2.0",
                    "id": srv_id,
                    "result": Value::Null
                }));
                continue;
            }
            if msg.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics") {
                if let Some(params) = msg.get("params") {
                    if params.get("uri").and_then(Value::as_str) == Some(uri) && params.get("version").and_then(Value::as_i64) == Some(version) {
                        if let Some(arr) = params.get("diagnostics").and_then(Value::as_array) {
                            latest_diags = Some(arr.clone());
                        }
                    }
                }
            }
            if msg.get("id").and_then(Value::as_i64) == Some(req_id) && msg.get("method").is_none() {
                assert!(
                    msg.get("error").is_none(),
                    "waitForDiagnostics error on {mutant_file} v{version}: {msg}"
                );
                break;
            }
        }
        format_diagnostics_as_compiled(mutant_file, &latest_diags.expect("missing diagnostics for URI and version"))
    }

    fn open_and_check(&mut self, uri: &str, mutant_file: &str, text: &str) -> Compiled {
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": 1,
                    "text": text
                }
            }
        }));
        self.wait_version_compiled(uri, mutant_file, 1)
    }

    fn change_and_check(
        &mut self,
        uri: &str,
        mutant_file: &str,
        version: i64,
        text: &str,
    ) -> Compiled {
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "version": version
                },
                "contentChanges": [{ "text": text }]
            }
        }));
        self.wait_version_compiled(uri, mutant_file, version)
    }
}

impl Drop for LeanServerSession {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn format_diagnostics_as_compiled(mutant_file: &str, diags: &[Value]) -> Compiled {
    let mut out = String::new();
    let mut has_error = false;
    for d in diags {
        let sev = d.get("severity").and_then(Value::as_i64).unwrap_or(1);
        let line_1based = d
            .pointer("/range/start/line")
            .and_then(Value::as_u64)
            .unwrap_or(0)
            + 1;
        let col_1based = d
            .pointer("/range/start/character")
            .and_then(Value::as_u64)
            .unwrap_or(0)
            + 1;
        let msg = d.get("message").and_then(Value::as_str).unwrap_or("");
        let kind = match sev {
            1 => {
                has_error = true;
                "error"
            }
            2 => "warning",
            _ => "info",
        };
        out.push_str(&format!("{mutant_file}:{line_1based}:{col_1based}: {kind}: {msg}\n"));
    }
    Compiled {
        code: Some(if has_error { 1 } else { 0 }),
        out,
    }
}

fn consumer_header_for_def_mutation(label: &str) -> Option<&'static str> {
    match label {
        "STC_M02_phi3_drops_cubic_term" => Some("private theorem phi3_cancel_core"),
        "STC_M14_tseitin_clause4to3_polarity_flip" => Some("private theorem compileClause4To3_fibre"),
        "STC_M16_width3_transfer_drops_unused_var_scale" => {
            Some("theorem conditional_signedSum_width3_subexp_transfer")
        }
        _ => None,
    }
}

fn is_top_level_cut_starter(line: &str) -> bool {
    const STARTERS: &[&str] = &[
        "/--",
        "/-! ##",
        "theorem ",
        "private theorem ",
        "def ",
        "private def ",
        "abbrev ",
        "structure ",
        "inductive ",
        "end ",
    ];
    STARTERS.iter().any(|s| line.starts_with(s))
}

fn build_mutant_with_decl_cutoff(
    original: &str,
    label: &str,
    old: &str,
    new: &str,
    outer_namespace: &str,
) -> (String, usize) {
    let anchor_pos = original.find(old).expect("unique anchor must exist");
    let mutated = original.replacen(old, new, 1);
    let mut search_pos = anchor_pos + new.len();
    if let Some(consumer) = consumer_header_for_def_mutation(label) {
        let rel = mutated[search_pos..]
            .find(consumer)
            .expect("declared consumer theorem must exist after definition");
        search_pos += rel + consumer.len();
    }
    let line_break = mutated[search_pos..]
        .find('\n')
        .map_or(mutated.len(), |off| search_pos + off);
    let mut idx = (line_break + 1).min(mutated.len());
    while idx < mutated.len() {
        let next_nl = mutated[idx..]
            .find('\n')
            .map_or(mutated.len(), |off| idx + off);
        let line = &mutated[idx..next_nl];
        if is_top_level_cut_starter(line) {
            let prefix = mutated[..idx].trim_end_matches('\n');
            let cut_line = prefix.split('\n').count() + 1;
            let truncated = format!("{prefix}\nend {outer_namespace}\n");
            return (truncated, cut_line);
        }
        idx = next_nl + 1;
    }
    let cut_line = mutated.split('\n').count() + 1;
    (mutated, cut_line)
}

const CROSSING_MUTATIONS: &[Mutation] = &[
    // --- Part 1 (3 mutations) ---
    (
        "STC_M01_two_crossing3_coeff_one",
        "theorem two_crossing3_eq_add (x y u v : Block3) :\n    2 * crossing3 x y u v = pieceR x y u v + pieceC x y u v := by",
        "theorem two_crossing3_eq_add (x y u v : Block3) :\n    1 * crossing3 x y u v = pieceR x y u v + pieceC x y u v := by",
    ),
    (
        "STC_M02_phi3_drops_cubic_term",
        "    (q1 && p2 && p3)) (p1 && q2 && p3)) (p1 && p2 && q3)",
        "    (q1 && p2 && p3)) (p1 && q2 && p3)) false",
    ),
    (
        "STC_M03_abs_failure_count_off_by_one",
        "theorem absFailureCount_eq_448 : absFailureCount = 448 := by",
        "theorem absFailureCount_eq_448 : absFailureCount = 447 := by",
    ),
    // --- Part 2 (4 mutations) ---
    (
        "STC_M04_nonneg_rank_sum_ge_65",
        "    (hCol : HasRatFactorRank (colSplitTensorQ C') rCol) :\n    nonnegDecompScope.costMeasure ≠ \"\" ∧ 64 ≤ rRow + rCol := by",
        "    (hCol : HasRatFactorRank (colSplitTensorQ C') rCol) :\n    nonnegDecompScope.costMeasure ≠ \"\" ∧ 65 ≤ rRow + rCol := by",
    ),
    (
        "STC_M05_pieceR_row_rank_7",
        "theorem pieceR_row_exact_rank_8 :\n    ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceR)) 8 := by",
        "theorem pieceR_row_exact_rank_8 :\n    ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceR)) 7 := by",
    ),
    (
        "STC_M06_pieceR_diag_rank_28",
        "theorem pieceR_diag_exact_rank_29 :\n    ExactRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceR)) 29 := by",
        "theorem pieceR_diag_exact_rank_29 :\n    ExactRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceR)) 28 := by",
    ),
    (
        "STC_M07_lemma2_sum_wrong_power",
        "theorem sum_pieceALambda_eq_two_pow_crossing (lam : Nat) (x y u v : Fin lam → Bool) :\n    finSum (n := numBlocks3 lam + 1) (fun i => pieceALambda lam i.val x y u v) =\n      (2 ^ numBlocks3 lam : Int) * crossingLambda lam x y u v := by",
        "theorem sum_pieceALambda_eq_two_pow_crossing (lam : Nat) (x y u v : Fin lam → Bool) :\n    finSum (n := numBlocks3 lam + 1) (fun i => pieceALambda lam i.val x y u v) =\n      (2 ^ (numBlocks3 lam + 1) : Int) * crossingLambda lam x y u v := by",
    ),
    // --- Part 3 (4 mutations) ---
    (
        "STC_M08_surrounding_net_drops_two_pow",
        "    (2 ^ crossings.length : Int) * evalTensorNet (unsplitCrossingNet wireDims restFactors crossings) =\n      ((OmegaCodex.Computation.SignedSumCount.allVecs crossings.length).map (fun σ =>\n        evalPlan (branchFactoredNet wireDims restFactors crossings σ) (branchPlans σ))).sum := by",
        "    evalTensorNet (unsplitCrossingNet wireDims restFactors crossings) =\n      ((OmegaCodex.Computation.SignedSumCount.allVecs crossings.length).map (fun σ =>\n        evalPlan (branchFactoredNet wireDims restFactors crossings σ) (branchPlans σ))).sum := by",
    ),
    (
        "STC_M09_ops_trie_off_by_one",
        "theorem opsTrie_sound (n : Nat) (edges : List WEdge) (lb : MaskTrie)\n    (hcheck : checkOpsTrie n edges lb = true) :\n    ∀ t : ContractionTree, validContractionTree n t = true →\n      trieLookup lb (List.replicate n true) ≤ treeOps n edges t := by",
        "theorem opsTrie_sound (n : Nat) (edges : List WEdge) (lb : MaskTrie)\n    (hcheck : checkOpsTrie n edges lb = true) :\n    ∀ t : ContractionTree, validContractionTree n t = true →\n      trieLookup lb (List.replicate n true) + 1 ≤ treeOps n edges t := by",
    ),
    (
        "STC_M10_framed64_unsplit_min_ops_inflated",
        "    (∀ t : ContractionTree, validContractionTree 8 t = true →\n      2751496192 ≤ treeOps 8 (framedUnsplitEdges 64 2 4) t ∧",
        "    (∀ t : ContractionTree, validContractionTree 8 t = true →\n      2751496193 ≤ treeOps 8 (framedUnsplitEdges 64 2 4) t ∧",
    ),
    (
        "STC_M11_ladder1_direction_flipped",
        "      treeOps 4 (ladderUnsplitEdges 1) ladder1UnsplitTree <\n        treeOps 6 (ladderBranchEdges 1 [false]) tR +\n        treeOps 6 (ladderBranchEdges 1 [true]) tC + 2 ∧",
        "      treeOps 6 (ladderBranchEdges 1 [false]) tR +\n        treeOps 6 (ladderBranchEdges 1 [true]) tC + 2 <\n        treeOps 4 (ladderUnsplitEdges 1) ladder1UnsplitTree ∧",
    ),
    // --- Part 4 (2 mutations) ---
    (
        "STC_M12_upper_cert_outcome_swapped",
        "    (c.outcome = .netSaving →\n      c.ledger.totalArithOps < treeOps c.nBaseNodes c.baseEdges c.baseTree ∧\n      c.ledger.peakMemoryEntries < treePeak c.nBaseNodes c.baseEdges c.baseTree) ∧",
        "    (c.outcome = .overheadDominates →\n      c.ledger.totalArithOps < treeOps c.nBaseNodes c.baseEdges c.baseTree ∧\n      c.ledger.peakMemoryEntries < treePeak c.nBaseNodes c.baseEdges c.baseTree) ∧",
    ),
    (
        "STC_M13_pseudometric_drops_separation_hyp",
        "theorem eq_of_dist_le_zero_of_separated {P : Type} (pm : RatPseudometric P)\n    (hsep : MetricSeparated pm) {u v : P} (hle : pm.dist u v ≤ 0) : u = v :=\n  hsep u v (le_antisymm hle (pm.dist_nonneg u v))",
        "theorem eq_of_dist_le_zero_of_separated {P : Type} (pm : RatPseudometric P)\n    {u v : P} (hle : pm.dist u v ≤ 0) : u = v :=\n  rfl",
    ),
    // --- Part 5 (3 mutations) ---
    (
        "STC_M14_tseitin_clause4to3_polarity_flip",
        "     [ [(w, false), l₀, l₁],\n       [(w, true), negLit l₀],\n       [(w, true), negLit l₁],\n       [(w, true), l₂, l₃] ])",
        "     [ [(w, false), l₀, l₁],\n       [(w, true), negLit l₀],\n       [(w, true), negLit l₁],\n       [(w, false), l₂, l₃] ])",
    ),
    (
        "STC_M15_compile_nodup_drops_first_two_ne",
        "theorem compileWidth4To3CNF_nodup (nextVar : Nat) (φ : SignedSumCount.CNF)\n    (hnd : φ.Nodup)\n    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < nextVar)\n    (hdist : ∀ l₀ l₁ l₂ l₃ : SignedSumCount.Lit, [l₀, l₁, l₂, l₃] ∈ φ → l₀ ≠ l₁) :\n    (compileWidth4To3CNF nextVar φ).2.Nodup := by",
        "theorem compileWidth4To3CNF_nodup (nextVar : Nat) (φ : SignedSumCount.CNF)\n    (hnd : φ.Nodup)\n    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < nextVar) :\n    (compileWidth4To3CNF nextVar φ).2.Nodup := by",
    ),
    (
        "STC_M16_width3_transfer_drops_unused_var_scale",
        "      let bits := encodeCnfBits 3 numV₃ φ₃\n      let (cnt, steps) := solver3.countModels3 numV₃ φ₃ bits\n      ((2 ^ unused : Int) * (2 * (cnt : Int) - (2 ^ n_occ : Int)), steps + 2)",
        "      let bits := encodeCnfBits 3 numV₃ φ₃\n      let (cnt, steps) := solver3.countModels3 numV₃ φ₃ bits\n      (2 * (cnt : Int) - (2 ^ n_occ : Int), steps + 2)",
    ),
];

const REFRAMING_MUTATIONS: &[Mutation] = &[
    // --- Part 2 ---
    (
        "STR_M17_hadamard_ccz_mixed_signed_sum_wrong",
        "    hadamardDiagHadamard 3 [[0, 1, 2], [0, 1], [2]] (zeroFin 3) (zeroFin 3) = GI.ofInt (-2) ∧\n    signedSum 3 [[0, 1, 2], [0, 1], [2]] = -2 ∧\n    models 3 [[0, 1, 2], [0, 1], [2]] = 3 ∧",
        "    hadamardDiagHadamard 3 [[0, 1, 2], [0, 1], [2]] (zeroFin 3) (zeroFin 3) = GI.ofInt 2 ∧\n    signedSum 3 [[0, 1, 2], [0, 1], [2]] = 2 ∧\n    models 3 [[0, 1, 2], [0, 1], [2]] = 3 ∧",
    ),
    // --- Part 3 ---
    (
        "STR_M18_deg2_ccz_obstruction_relaxed_to_deg3",
        "theorem no_deg2_poly_agrees_with_ccz (q : Poly) (hdeg : degree q ≤ 2) :\n    ¬ (∀ x ∈ allVecs 3, evalPoly x q = evalPoly x [[0, 1, 2]]) := by",
        "theorem no_deg2_poly_agrees_with_ccz (q : Poly) (hdeg : degree q ≤ 3) :\n    ¬ (∀ x ∈ allVecs 3, evalPoly x q = evalPoly x [[0, 1, 2]]) := by",
    ),
    // --- Part 4 ---
    (
        "STR_M19_dpr_drops_second_branch",
        "theorem crossingDPR_sound (W : Quad3 → Int) :\n    2 * pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W q * crossingXQuad q) () =\n      pushforward intAddMonoid allPairs64 (fun _ => ())\n        (pushforward intAddMonoid allQuad3 rowBoundary (fun q => W q * pieceRQuad q)) () +\n      pushforward intAddMonoid allPairs64 (fun _ => ())\n        (pushforward intAddMonoid allQuad3 colBoundary (fun q => W q * pieceCQuad q)) () := by",
        "theorem crossingDPR_sound (W : Quad3 → Int) :\n    2 * pushforward intAddMonoid allQuad3 (fun _ => ()) (fun q => W q * crossingXQuad q) () =\n      pushforward intAddMonoid allPairs64 (fun _ => ())\n        (pushforward intAddMonoid allQuad3 rowBoundary (fun q => W q * pieceRQuad q)) () := by",
    ),
    (
        "STR_M20_receipt_accepts_unmet_dynamics_terms",
        "    verifyReceipt hostTerms nonnegObstructionReceipt = true ∧\n    verifyReceipt hostTerms dynamicsSeparateReceipt = false := by",
        "    verifyReceipt hostTerms nonnegObstructionReceipt = true ∧\n    verifyReceipt hostTerms dynamicsSeparateReceipt = true := by",
    ),
];

struct VerifiedSuiteOutcome {
    crossing_sha256: String,
    reframing_sha256: String,
    crossing_orig_ok: bool,
    crossing_orig_out: String,
    reframing_orig_ok: bool,
    reframing_orig_out: String,
    mutant_faults: Vec<String>,
}

static VERIFIED_SUITE_OUTCOME: OnceLock<VerifiedSuiteOutcome> = OnceLock::new();

fn execute_module_session(
    lean_bin: &Path,
    workspace_dir: &Path,
    lake_target: &str,
    harness: &Harness,
    outer_namespace: &str,
    mutations: &[Mutation],
) -> (Compiled, Vec<String>) {
    ensure_prebuilt_olean(lean_bin, workspace_dir, lake_target);
    let original = harness.original();

    let session_dir = ScratchMutantDir::create();
    let session_dir_copy = session_dir.path.clone();
    let session_file = session_dir.path.join(harness.mutant_file);
    std::fs::write(&session_file, &original).expect("write full original to scratch");
    let uri = file_uri(&session_file);

    let mut server = LeanServerSession::start(lean_bin, workspace_dir);
    let orig_compiled = server.open_and_check(&uri, harness.mutant_file, &original);
    if !orig_compiled.ok() || orig_compiled.out.contains(": warning:") {
        return (
            orig_compiled,
            vec![format!("{} positive control had diagnostics", harness.source)],
        );
    }

    // Order mutants in strictly decreasing anchor byte offset so every didChange preserves
    // the already-elaborated prefix `1..anchor_pos` in Lean's in-RAM incremental snapshot.
    let mut indexed: Vec<(usize, Mutation)> = mutations
        .iter()
        .copied()
        .map(|m| (original.find(m.1).expect("unique anchor"), m))
        .collect();
    indexed.sort_by(|a, b| b.0.cmp(&a.0));

    let mut faults = Vec::new();
    for (step, (_, (label, old, new))) in indexed.into_iter().enumerate() {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!("{label}: anchor occurs {count} times"));
            continue;
        }
        let (mutant_src, cut_line) =
            build_mutant_with_decl_cutoff(&original, label, old, new, outer_namespace);

        // Stage mutant file on disk in an isolated ScratchMutantDir and verify RAII cleanup.
        let per_mutant_dir = ScratchMutantDir::create();
        let per_mutant_dir_copy = per_mutant_dir.path.clone();
        std::fs::write(per_mutant_dir.path.join(harness.mutant_file), &mutant_src)
            .expect("write staged mutant");
        let version = (step + 2) as i64;
        let res = server.change_and_check(&uri, harness.mutant_file, version, &mutant_src);
        drop(per_mutant_dir);
        assert!(
            !per_mutant_dir_copy.exists(),
            "ScratchMutantDir failed to remove {}",
            per_mutant_dir_copy.display()
        );

        if res.ok() {
            faults.push(format!("{label}: mutant unexpectedly compiled"));
            continue;
        }
        let errs = located_errors(&res.out, harness.mutant_file);
        let Some(&first_err_line) = errs.first() else {
            faults.push(format!(
                "{label}: failed without a located error in {}:\n{}",
                harness.mutant_file, res.out
            ));
            continue;
        };
        let anchor = original.find(old).expect("checked unique anchor");
        let expected_pos = if let Some(consumer) = consumer_header_for_def_mutation(label) {
            mutant_src.find(consumer).expect("consumer in elaborated prefix")
        } else if old.starts_with("theorem ") { anchor } else {
            mutant_src[..anchor].rfind("\ntheorem ").expect("enclosing theorem") + 1
        };
        let first_line = mutant_src[..expected_pos].lines().count() + 1;
        if !(first_line..cut_line).contains(&first_err_line) {
            faults.push(format!("{label}: diagnostic outside intended declaration ({first_line}..{cut_line}):\n{}", res.out));
            continue;
        }
        let decl = mutant_src[expected_pos..].lines().next().unwrap_or_default();
        eprintln!(
            "killed {label} at {}:{first_err_line} (cut_line={cut_line}, decl={decl})",
            harness.mutant_file
        );
    }

    drop(server);
    drop(session_dir);
    assert!(
        !session_dir_copy.exists(),
        "ScratchMutantDir failed to remove {}",
        session_dir_copy.display()
    );
    (orig_compiled, faults)
}

fn get_or_run_verified_suite() -> &'static VerifiedSuiteOutcome {
    VERIFIED_SUITE_OUTCOME.get_or_init(|| {
        let root = repo_root();
        let mono_ws = root.join("atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4");
        let lean_bin = resolve_lean_bin_dir();

        let sha_c = sha256_file(CROSSING_SOURCE).expect("crossing sha256");
        let sha_r = sha256_file(REFRAMING_SOURCE).expect("reframing sha256");

        let (orig_c, mut faults) = execute_module_session(
            &lean_bin,
            &root,
            CROSSING_TARGET,
            &CROSSING_HARNESS,
            CROSSING_NAMESPACE,
            CROSSING_MUTATIONS,
        );
        let (orig_r, faults_r) = execute_module_session(
            &lean_bin,
            &mono_ws,
            REFRAMING_TARGET,
            &REFRAMING_HARNESS,
            REFRAMING_NAMESPACE,
            REFRAMING_MUTATIONS,
        );
        faults.extend(faults_r);

        assert_eq!(sha256_file(CROSSING_SOURCE).unwrap(), sha_c);
        assert_eq!(sha256_file(REFRAMING_SOURCE).unwrap(), sha_r);

        VerifiedSuiteOutcome {
            crossing_sha256: sha_c,
            reframing_sha256: sha_r,
            crossing_orig_ok: orig_c.ok() && !orig_c.out.contains(": warning:"),
            crossing_orig_out: orig_c.out,
            reframing_orig_ok: orig_r.ok() && !orig_r.out.contains(": warning:"),
            reframing_orig_out: orig_r.out,
            mutant_faults: faults,
        }
    })
}

#[test]
fn scratch_dir_avoids_tmp_and_cleans_up_on_drop() {
    let dir = ScratchMutantDir::create();
    let captured_path = dir.path.clone();
    assert!(captured_path.is_dir());
    assert!(captured_path.starts_with(scratch_root()));
    let file_name = captured_path
        .file_name()
        .and_then(|s| s.to_str())
        .expect("utf8 scratch dir name");
    assert!(file_name.starts_with("omega_g09_mut_"));

    let marker = captured_path.join("probe.lean");
    std::fs::write(&marker, "-- scratch probe\n").expect("write marker");
    assert!(marker.is_file());

    drop(dir);
    assert!(!captured_path.exists());
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(CROSSING_MUTATIONS.len(), 16);
    assert_eq!(REFRAMING_MUTATIONS.len(), 4);
    CROSSING_HARNESS.assert_table_well_formed(CROSSING_MUTATIONS);
    REFRAMING_HARNESS.assert_table_well_formed(REFRAMING_MUTATIONS);

    let mut all_labels = BTreeSet::new();
    let crossing_orig = CROSSING_HARNESS.original();
    for &(label, old, new) in CROSSING_MUTATIONS {
        assert!(all_labels.insert(label), "duplicate mutation label {label}");
        let anchor_line = crossing_orig[..crossing_orig.find(old).unwrap()].split('\n').count();
        let (_, cut_line) =
            build_mutant_with_decl_cutoff(&crossing_orig, label, old, new, CROSSING_NAMESPACE);
        assert!(cut_line > anchor_line, "{label}: cut_line {cut_line} <= anchor_line {anchor_line}");
    }
    let reframing_orig = REFRAMING_HARNESS.original();
    for &(label, old, new) in REFRAMING_MUTATIONS {
        assert!(all_labels.insert(label), "duplicate mutation label {label}");
        let anchor_line = reframing_orig[..reframing_orig.find(old).unwrap()].split('\n').count();
        let (_, cut_line) =
            build_mutant_with_decl_cutoff(&reframing_orig, label, old, new, REFRAMING_NAMESPACE);
        assert!(cut_line > anchor_line, "{label}: cut_line {cut_line} <= anchor_line {anchor_line}");
    }
    assert_eq!(all_labels.len(), 20);
}

fn mutation_gate_enabled(test: &str) -> bool {
    gate_on(test)
}

#[test]
fn original_compiles() {
    if !mutation_gate_enabled("original_compiles") {
        return;
    }
    let out = get_or_run_verified_suite();
    assert_eq!(
        sha256_file(CROSSING_SOURCE).expect("crossing sha256"),
        out.crossing_sha256
    );
    assert_eq!(
        sha256_file(REFRAMING_SOURCE).expect("reframing sha256"),
        out.reframing_sha256
    );
    assert!(
        out.crossing_orig_ok,
        "{CROSSING_SOURCE} failed positive control:\n{}",
        out.crossing_orig_out
    );
    assert!(
        out.reframing_orig_ok,
        "{REFRAMING_SOURCE} failed positive control:\n{}",
        out.reframing_orig_out
    );
}

#[test]
fn mutations_fail_to_compile() {
    if !mutation_gate_enabled("mutations_fail_to_compile") {
        return;
    }
    let out = get_or_run_verified_suite();
    assert_eq!(
        sha256_file(CROSSING_SOURCE).expect("crossing sha256"),
        out.crossing_sha256
    );
    assert_eq!(
        sha256_file(REFRAMING_SOURCE).expect("reframing sha256"),
        out.reframing_sha256
    );
    assert!(
        out.crossing_orig_ok && out.reframing_orig_ok,
        "positive control failed before checking mutants"
    );
    assert!(
        out.mutant_faults.is_empty(),
        "surviving or malformed mutants:\n{}",
        out.mutant_faults.join("\n")
    );
}
