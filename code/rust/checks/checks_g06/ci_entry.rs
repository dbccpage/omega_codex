//! Container entry point of the local CI runner: sync a clean checkout of one
//! commit, then plan or run its checks. (Port of `scripts/local_ci/ci_entry.py`.)
//!
//!   ci_entry plan --sha S --base B [--all] [--waive GLOB ...]   -> /out/plan.json
//!   ci_entry run  --sha S --toolchains python,lean [--allow-skip CHECK ...]
//!                 [--timeout SECONDS]                -> /out/results-<toolchains>.json
//!
//! /src  : the repository's *common* git directory, mounted read-only. Linked
//!         worktrees work because their objects and refs live there.
//! /work : one persistent Docker volume with the clean checkout and the .lake /
//!         cargo caches. Runs are serialized by an exclusive lock on
//!         /work/.omega-ci.lock.
//! /out  : a directory unique to this invocation, created by run.ps1.
//!
//! Result statuses: PASS, FAIL, TIMEOUT, SKIPPED (exit 0 but tests were skipped,
//! which is not a pass unless explicitly allowed), NOT_RUN (a prerequisite
//! failed).
//!
//! What this port does and does not establish. The functions are exercised by
//! tests on temporary git repositories and scripted runners; no container was
//! started and the POSIX-only parts (process-group kill) were not compiled or
//! run on the Windows host this was written on. `anomalon/omega_engine_operations/operations/cicd/local_ci/README.md`
//! calls the Docker runner retired; its `Dockerfile` names this binary as the entry point
//! and the selector binary under `/opt/omega-ci/bin`.
//!
//! Programs started: see [`PROGRAM_INVOCATIONS`] (the Rust selector), the one place to rewire.
//! The commands of the individual checks are not in this module at all: they
//! are the `cmd` arrays of plan.json, written by the selector.
//!
//! Skip detection ([`skipped_count`]) reads the wording of unittest
//! (`skipped=N`) and pytest (`N skipped`) only. `cargo test` reports
//! `N ignored`, which these patterns do not count: a plan item that runs
//! `cargo test` with ignored tests is classified PASS.

use crate::jobj;
use crate::pyjson::J;
use std::collections::BTreeSet;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

// ---------------------------------------------------------------- the one rewiring table

/// A Python program this entry point starts.
pub struct ProgramInvocation {
    /// What the program is used for here.
    pub role: &'static str,
    /// The command line up to, not including, the arguments this module adds.
    pub argv: &'static [&'static str],
    /// The arguments this module appends and what it expects back.
    pub contract: &'static str,
}

/// Every program this module starts itself: the Rust selector `select_checks` (crate
/// checks_g07). Moving it is an edit of `argv` here and nowhere else.
///
/// `ci_entry.py` imported `select_checks` from its own directory and called
/// `select_checks.select(files, run_all, waive)` in-process with
/// `select_checks.ROOT` set to the checkout. Here the same selector is started
/// as a program with `OMEGA_ROOT` set to the checkout; its `--json` output is
/// the same dictionary. `/opt/omega-ci` is where `run.ps1` mounts
/// `anomalon/omega_engine_operations/operations/cicd/local_ci` and where the `Dockerfile` copies it.
pub const PROGRAM_INVOCATIONS: [ProgramInvocation; 1] = [ProgramInvocation {
    role: "selector",
    argv: &["/opt/omega-ci/bin/select_checks"],
    contract: "--json [--all] [--waive GLOB ...] [--files PATH ...] with OMEGA_ROOT=<checkout>; \
               prints one JSON object with a `plan` array on stdout and exits 0",
}];

fn selector_invocation() -> &'static ProgramInvocation {
    PROGRAM_INVOCATIONS.iter().find(|p| p.role == "selector").expect("selector entry")
}

// ---------------------------------------------------------------- constants

const GIT: &str = "git";

/// Lean items run with the same strictness as the hosted Lean job.
pub const STRICT_LEAN_ENV: [(&str, &str); 1] = [("OMEGA_REQUIRE_LEAN_ARTIFACTS", "1")];

/// Used for `CARGO_TARGET_DIR` when the environment does not set it.
pub const DEFAULT_CARGO_TARGET_DIR: &str = "/work/cargo-target";

/// The directories of one invocation. `Default` is the container layout.
#[derive(Clone, Debug)]
pub struct Paths {
    pub src: PathBuf,
    pub work: PathBuf,
    pub out: PathBuf,
    pub lock: PathBuf,
}

impl Default for Paths {
    fn default() -> Self {
        Paths {
            src: PathBuf::from("/src"),
            work: PathBuf::from("/work/repo"),
            out: PathBuf::from("/out"),
            lock: PathBuf::from("/work/.omega-ci.lock"),
        }
    }
}

/// `Refused` is the Python `RuntimeError` / `PlanMismatch` (exit 3, "local CI
/// refused: ..."); `Failed` is any other error the Python let escape (exit 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CiError {
    Refused(String),
    Failed(String),
}

impl std::fmt::Display for CiError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CiError::Refused(m) | CiError::Failed(m) => f.write_str(m),
        }
    }
}

fn failed(context: impl std::fmt::Display, e: impl std::fmt::Display) -> CiError {
    CiError::Failed(format!("{context}: {e}"))
}

// ---------------------------------------------------------------- lock

/// Exclusive, released by the OS when the process exits (even on a crash). The
/// lock lives as long as the returned file is open.
pub fn acquire_lock(path: &Path) -> Result<File, CiError> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| failed(parent.display(), e))?;
    }
    let fh = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(path)
        .map_err(|e| failed(path.display(), e))?;
    match fh.try_lock() {
        Ok(()) => Ok(fh),
        Err(_) => Err(CiError::Refused(format!("another local CI run holds {}", path.display()))),
    }
}

// ---------------------------------------------------------------- git

fn sh(cmd: &[&str], cwd: Option<&Path>) -> Result<(), CiError> {
    let mut command = Command::new(cmd[0]);
    command.args(&cmd[1..]);
    if let Some(dir) = cwd {
        command.current_dir(dir);
    }
    let status = command.status().map_err(|e| failed(cmd.join(" "), e))?;
    if status.success() {
        Ok(())
    } else {
        Err(CiError::Failed(format!("Command {cmd:?} returned non-zero exit status {status}")))
    }
}

fn captured(cmd: &[&str], cwd: &Path) -> Result<String, CiError> {
    let out = Command::new(cmd[0])
        .args(&cmd[1..])
        .current_dir(cwd)
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| failed(cmd.join(" "), e))?;
    if !out.status.success() {
        return Err(CiError::Failed(format!("Command {cmd:?} returned non-zero exit status {}", out.status)));
    }
    String::from_utf8(out.stdout).map_err(|e| failed(cmd.join(" "), e))
}

fn path_str(p: &Path) -> Result<&str, CiError> {
    p.to_str().ok_or_else(|| CiError::Failed(format!("path is not UTF-8: {}", p.display())))
}

/// Exact tree of `sha` with LF line endings; keeps only the build caches
/// (`.lake`) between runs. `sha` must be the full commit id: anything `git
/// rev-parse HEAD` does not print back is refused.
pub fn sync(paths: &Paths, sha: &str) -> Result<(), CiError> {
    let (src, work) = (path_str(&paths.src)?, path_str(&paths.work)?);
    if !paths.work.join(".git").is_dir() {
        sh(&[GIT, "clone", "--quiet", "--shared", "--no-checkout", src, work], None)?;
    }
    let w = Some(paths.work.as_path());
    sh(&[GIT, "-c", "core.autocrlf=false", "fetch", "--quiet", "--no-tags", src, sha], w)?;
    sh(&[GIT, "-c", "core.autocrlf=false", "checkout", "--quiet", "--force", "--detach", sha], w)?;
    sh(&[GIT, "clean", "-ffdxq", "-e", ".lake"], w)?;
    // Best effort, as in the original: the base ref may be absent.
    let _ = Command::new(GIT)
        .args(["fetch", "--quiet", "--no-tags", src, "+refs/remotes/origin/main:refs/remotes/origin/main"])
        .current_dir(&paths.work)
        .status();
    let head = captured(&[GIT, "rev-parse", "HEAD"], &paths.work)?.trim().to_string();
    if head != sha {
        return Err(CiError::Refused(format!("checkout is at {head}, expected {sha}")));
    }
    Ok(())
}

// ---------------------------------------------------------------- verdicts

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Sum of the numbers in `skipped=<digits>` (unittest) and `<digits> skipped`
/// (pytest), each at a word boundary, as the regular expressions
/// `\bskipped=(\d+)` and `\b(\d+) skipped\b` find them. Saturates at u128::MAX.
pub fn skipped_count(output: &str) -> u128 {
    let chars: Vec<char> = output.chars().collect();
    let starts_with = |at: usize, word: &str| {
        let w: Vec<char> = word.chars().collect();
        chars.len() >= at + w.len() && chars[at..at + w.len()] == w[..]
    };
    let number = |from: usize, to: usize| -> u128 {
        chars[from..to].iter().collect::<String>().parse().unwrap_or(u128::MAX)
    };
    let digits_end = |from: usize| -> usize {
        let mut end = from;
        while end < chars.len() && chars[end].is_ascii_digit() {
            end += 1;
        }
        end
    };
    let boundary_before = |at: usize| at == 0 || !is_word(chars[at - 1]);
    let mut total: u128 = 0;
    let mut i = 0;
    while i < chars.len() {
        // skipped=<digits>
        if boundary_before(i) && starts_with(i, "skipped=") {
            let from = i + "skipped=".len();
            let end = digits_end(from);
            if end > from {
                total = total.saturating_add(number(from, end));
                i = end;
                continue;
            }
        }
        i += 1;
    }
    i = 0;
    while i < chars.len() {
        // <digits> skipped
        if boundary_before(i) && chars[i].is_ascii_digit() {
            let end = digits_end(i);
            let after = end + " skipped".len();
            if starts_with(end, " skipped") && (after == chars.len() || !is_word(chars[after])) {
                total = total.saturating_add(number(i, end));
                i = after;
            } else {
                i = end;
            }
            continue;
        }
        i += 1;
    }
    total
}

/// How a command ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rc {
    /// Exit code; negative for death by signal `-n` (POSIX).
    Code(i32),
    Timeout,
}

impl std::fmt::Display for Rc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Rc::Code(c) => write!(f, "{c}"),
            Rc::Timeout => f.write_str("TIMEOUT"),
        }
    }
}

pub fn classify(rc: Rc, output: &str, allowed_skip: bool) -> &'static str {
    match rc {
        Rc::Timeout => "TIMEOUT",
        Rc::Code(c) if c != 0 => "FAIL",
        Rc::Code(_) if skipped_count(output) != 0 && !allowed_skip => "SKIPPED",
        Rc::Code(_) => "PASS",
    }
}

// ---------------------------------------------------------------- plan.json

/// Reads JSON keeping the order of object keys (plan.json is rewritten with two
/// keys appended; `serde_json` here would sort them).
pub fn parse_json(text: &str) -> Result<J, String> {
    let chars: Vec<char> = text.chars().collect();
    let mut pos = 0;
    let value = parse_value(&chars, &mut pos)?;
    skip_ws(&chars, &mut pos);
    if pos != chars.len() {
        return Err(format!("unexpected text after the JSON value at character {pos}"));
    }
    Ok(value)
}

fn skip_ws(c: &[char], pos: &mut usize) {
    while *pos < c.len() && matches!(c[*pos], ' ' | '\t' | '\n' | '\r') {
        *pos += 1;
    }
}

fn expect(c: &[char], pos: &mut usize, word: &str) -> Result<(), String> {
    for w in word.chars() {
        if c.get(*pos) != Some(&w) {
            return Err(format!("expected {word:?} at character {pos}"));
        }
        *pos += 1;
    }
    Ok(())
}

fn parse_value(c: &[char], pos: &mut usize) -> Result<J, String> {
    skip_ws(c, pos);
    match c.get(*pos) {
        None => Err("unexpected end of JSON".into()),
        Some('{') => {
            *pos += 1;
            let mut items: Vec<(String, J)> = Vec::new();
            skip_ws(c, pos);
            if c.get(*pos) == Some(&'}') {
                *pos += 1;
                return Ok(J::Obj(items));
            }
            loop {
                skip_ws(c, pos);
                let key = parse_string(c, pos)?;
                skip_ws(c, pos);
                expect(c, pos, ":")?;
                let value = parse_value(c, pos)?;
                // A repeated key keeps its first position and its last value, as in Python.
                match items.iter_mut().find(|(k, _)| *k == key) {
                    Some(slot) => slot.1 = value,
                    None => items.push((key, value)),
                }
                skip_ws(c, pos);
                match c.get(*pos) {
                    Some(',') => *pos += 1,
                    Some('}') => {
                        *pos += 1;
                        return Ok(J::Obj(items));
                    }
                    _ => return Err(format!("expected ',' or '}}' at character {pos}")),
                }
            }
        }
        Some('[') => {
            *pos += 1;
            let mut items = Vec::new();
            skip_ws(c, pos);
            if c.get(*pos) == Some(&']') {
                *pos += 1;
                return Ok(J::Arr(items));
            }
            loop {
                items.push(parse_value(c, pos)?);
                skip_ws(c, pos);
                match c.get(*pos) {
                    Some(',') => *pos += 1,
                    Some(']') => {
                        *pos += 1;
                        return Ok(J::Arr(items));
                    }
                    _ => return Err(format!("expected ',' or ']' at character {pos}")),
                }
            }
        }
        Some('"') => parse_string(c, pos).map(J::Str),
        Some('t') => expect(c, pos, "true").map(|()| J::Bool(true)),
        Some('f') => expect(c, pos, "false").map(|()| J::Bool(false)),
        Some('n') => expect(c, pos, "null").map(|()| J::Null),
        Some(_) => {
            let start = *pos;
            while *pos < c.len() && (c[*pos].is_ascii_digit() || matches!(c[*pos], '-' | '+' | '.' | 'e' | 'E')) {
                *pos += 1;
            }
            let token: String = c[start..*pos].iter().collect();
            if token.is_empty() {
                return Err(format!("unexpected character {:?} at character {start}", c[start]));
            }
            if let Ok(i) = token.parse::<i128>() {
                return Ok(J::Int(i));
            }
            // Not an integer that fits: keep the digits as written, after checking the shape.
            token.parse::<f64>().map_err(|_| format!("bad number {token:?} at character {start}"))?;
            Ok(J::Num(token))
        }
    }
}

fn parse_hex4(c: &[char], pos: &mut usize) -> Result<u32, String> {
    let digits: String = c.get(*pos..*pos + 4).ok_or("short \\u escape")?.iter().collect();
    *pos += 4;
    u32::from_str_radix(&digits, 16).map_err(|_| format!("bad \\u escape {digits:?}"))
}

fn parse_string(c: &[char], pos: &mut usize) -> Result<String, String> {
    if c.get(*pos) != Some(&'"') {
        return Err(format!("expected a string at character {pos}"));
    }
    *pos += 1;
    let mut out = String::new();
    loop {
        let ch = *c.get(*pos).ok_or("unterminated string")?;
        *pos += 1;
        match ch {
            '"' => return Ok(out),
            '\\' => {
                let esc = *c.get(*pos).ok_or("unterminated escape")?;
                *pos += 1;
                match esc {
                    '"' | '\\' | '/' => out.push(esc),
                    'b' => out.push('\u{08}'),
                    'f' => out.push('\u{0c}'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'u' => {
                        let hi = parse_hex4(c, pos)?;
                        let code = if (0xD800..0xDC00).contains(&hi) && c.get(*pos..*pos + 2) == Some(&['\\', 'u']) {
                            *pos += 2;
                            let lo = parse_hex4(c, pos)?;
                            if !(0xDC00..0xE000).contains(&lo) {
                                return Err("unpaired surrogate in \\u escape".into());
                            }
                            0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                        } else {
                            hi
                        };
                        out.push(char::from_u32(code).ok_or("unpaired surrogate in \\u escape")?);
                    }
                    other => return Err(format!("bad escape \\{other}")),
                }
            }
            other => out.push(other),
        }
    }
}

/// How Python's f-string shows a plan value in a message.
fn shown(v: Option<&J>) -> String {
    match v {
        None | Some(J::Null) => "None".into(),
        Some(J::Str(s)) => s.clone(),
        Some(other) => other.dumps(None, false),
    }
}

/// The plan in `out/plan.json`; refused unless it was made for `sha`.
pub fn load_plan(out: &Path, sha: &str) -> Result<J, CiError> {
    let path = out.join("plan.json");
    let text = std::fs::read_to_string(&path).map_err(|e| failed(path.display(), e))?;
    let res = parse_json(&text).map_err(|e| failed(path.display(), e))?;
    if res.as_obj().is_none() {
        return Err(CiError::Failed(format!("{}: not a JSON object", path.display())));
    }
    if res.get("sha").and_then(J::as_str) != Some(sha) {
        return Err(CiError::Refused(format!(
            "plan.json is for {}, not {sha}; refusing to run it",
            shown(res.get("sha"))
        )));
    }
    Ok(res)
}

// ---------------------------------------------------------------- arguments

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanArgs {
    pub sha: String,
    pub base: String,
    pub all: bool,
    pub waive: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunArgs {
    pub sha: String,
    pub toolchains: String,
    /// Seconds; a value below 1 times out at once.
    pub timeout: i64,
    pub allow_skip: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode {
    Plan(PlanArgs),
    Run(RunArgs),
    Help,
}

pub const USAGE: &str = "usage: ci_entry plan --sha SHA --base BASE [--all] [--waive [GLOB ...]]\n       \
                         ci_entry run --sha SHA --toolchains TOOLCHAINS [--timeout SECONDS] [--allow-skip [CHECK ...]]";

/// Reads the command line (without the program name). `Err` is the message for
/// a usage error (exit 2). Unlike argparse, option names must be written in
/// full; `--name=value` is accepted for single-valued options.
pub fn parse_args(args: &[String]) -> Result<Mode, String> {
    let Some(mode) = args.first() else {
        return Err("the following arguments are required: mode".into());
    };
    if mode == "-h" || mode == "--help" {
        return Ok(Mode::Help);
    }
    let (singles, flags, lists): (&[&str], &[&str], &[&str]) = match mode.as_str() {
        "plan" => (&["--sha", "--base"], &["--all"], &["--waive"]),
        "run" => (&["--sha", "--toolchains", "--timeout"], &[], &["--allow-skip"]),
        other => return Err(format!("argument mode: invalid choice: '{other}' (choose from plan, run)")),
    };
    let mut single: Vec<(String, String)> = Vec::new();
    let mut flag: Vec<String> = Vec::new();
    let mut list: Vec<(String, Vec<String>)> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        let a = &args[i];
        i += 1;
        if a == "-h" || a == "--help" {
            return Ok(Mode::Help);
        }
        if let Some((name, value)) = a.split_once('=') {
            if singles.contains(&name) {
                single.retain(|(k, _)| k != name);
                single.push((name.to_string(), value.to_string()));
                continue;
            }
        }
        if singles.contains(&a.as_str()) {
            let Some(value) = args.get(i).filter(|v| !v.starts_with('-')) else {
                return Err(format!("argument {a}: expected one argument"));
            };
            i += 1;
            single.retain(|(k, _)| k != a);
            single.push((a.clone(), value.clone()));
        } else if flags.contains(&a.as_str()) {
            flag.push(a.clone());
        } else if lists.contains(&a.as_str()) {
            let mut values = Vec::new();
            while i < args.len() && !args[i].starts_with('-') {
                values.push(args[i].clone());
                i += 1;
            }
            list.retain(|(k, _)| k != a);
            list.push((a.clone(), values));
        } else {
            return Err(format!("unrecognized arguments: {a}"));
        }
    }
    let get = |name: &str| single.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone());
    let need = |names: &[&str]| -> Result<(), String> {
        let missing: Vec<&str> = names.iter().copied().filter(|n| get(n).is_none()).collect();
        if missing.is_empty() {
            Ok(())
        } else {
            Err(format!("the following arguments are required: {}", missing.join(", ")))
        }
    };
    let values = |name: &str| list.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone()).unwrap_or_default();
    if mode == "plan" {
        need(&["--sha", "--base"])?;
        Ok(Mode::Plan(PlanArgs {
            sha: get("--sha").expect("checked"),
            base: get("--base").expect("checked"),
            all: flag.iter().any(|f| f == "--all"),
            waive: values("--waive"),
        }))
    } else {
        need(&["--sha", "--toolchains"])?;
        let timeout = match get("--timeout") {
            None => 3600,
            Some(t) => t.parse::<i64>().map_err(|_| format!("argument --timeout: invalid int value: '{t}'"))?,
        };
        Ok(Mode::Run(RunArgs {
            sha: get("--sha").expect("checked"),
            toolchains: get("--toolchains").expect("checked"),
            timeout,
            allow_skip: values("--allow-skip"),
        }))
    }
}

// ---------------------------------------------------------------- plan

/// What the selector is asked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectorRequest {
    /// Changed files (empty with `run_all`).
    pub files: Vec<String>,
    pub run_all: bool,
    pub waive: Vec<String>,
    /// The checkout the selector reads (`OMEGA_ROOT`).
    pub root: PathBuf,
}

/// The selector's argument list after the program of [`PROGRAM_INVOCATIONS`].
/// A changed path that begins with `-` would be read as an option by the
/// selector's argument parser; the in-process call of the original had no such
/// limit.
pub fn selector_arguments(req: &SelectorRequest) -> Vec<String> {
    let mut args = vec!["--json".to_string()];
    if req.run_all {
        args.push("--all".into());
    }
    if !req.waive.is_empty() {
        args.push("--waive".into());
        args.extend(req.waive.iter().cloned());
    }
    args.push("--files".into());
    args.extend(req.files.iter().cloned());
    args
}

/// Starts the selector of [`PROGRAM_INVOCATIONS`] and returns its stdout.
pub fn run_selector(req: &SelectorRequest) -> Result<String, CiError> {
    let inv = selector_invocation();
    let out = Command::new(inv.argv[0])
        .args(&inv.argv[1..])
        .args(selector_arguments(req))
        .env("OMEGA_ROOT", &req.root)
        .stderr(std::process::Stdio::inherit())
        .output()
        .map_err(|e| failed(inv.argv.join(" "), e))?;
    if !out.status.success() {
        return Err(CiError::Failed(format!("selector {:?} returned non-zero exit status {}", inv.argv, out.status)));
    }
    String::from_utf8(out.stdout).map_err(|e| failed("selector output", e))
}

/// `plan` with the checkout step and the selector supplied by the caller.
pub fn plan_with(
    args: &PlanArgs,
    paths: &Paths,
    sync_fn: &mut dyn FnMut(&Paths, &str) -> Result<(), CiError>,
    select_fn: &mut dyn FnMut(&SelectorRequest) -> Result<String, CiError>,
) -> Result<i32, CiError> {
    sync_fn(paths, &args.sha)?;
    let mut files = Vec::new();
    if !args.all {
        let src = path_str(&paths.src)?;
        sh(&[GIT, "fetch", "--quiet", "--no-tags", src, &args.base], Some(&paths.work))?;
        let range = format!("{}...{}", args.base, args.sha);
        let diff = captured(&[GIT, "diff", "--name-only", "-z", &range], &paths.work)?;
        files = diff.split('\0').filter(|p| !p.is_empty()).map(str::to_string).collect();
    }
    let text = select_fn(&SelectorRequest {
        files,
        run_all: args.all,
        waive: args.waive.clone(),
        root: paths.work.clone(),
    })?;
    let mut res = parse_json(&text).map_err(|e| failed("selector output", e))?;
    if res.as_obj().is_none() {
        return Err(CiError::Failed("selector output: not a JSON object".into()));
    }
    res.set("sha", J::from(args.sha.as_str()));
    res.set("base", J::from(args.base.as_str()));
    let path = paths.out.join("plan.json");
    std::fs::write(&path, res.dumps(Some(1), false)).map_err(|e| failed(path.display(), e))?;
    Ok(0)
}

pub fn plan(args: &PlanArgs, paths: &Paths) -> Result<i32, CiError> {
    plan_with(args, paths, &mut sync, &mut run_selector)
}

// ---------------------------------------------------------------- run

#[cfg(unix)]
mod sys {
    extern "C" {
        /// POSIX kill(2); a negative pid addresses a process group.
        pub fn kill(pid: i32, sig: i32) -> i32;
    }
    pub const SIGKILL: i32 = 9;
}

fn kill_started(child: &Mutex<std::process::Child>, pid: u32) {
    #[cfg(unix)]
    {
        // The child was started as the leader of its own process group, so this
        // also stops descendants that still hold the output pipe.
        let _ = child;
        // SAFETY: plain system call with integer arguments; a stale group id
        // yields ESRCH, which is ignored.
        unsafe {
            sys::kill(-(pid as i32), sys::SIGKILL);
        }
    }
    #[cfg(not(unix))]
    {
        let _ = pid;
        if let Ok(mut c) = child.lock() {
            let _ = c.kill();
        }
    }
}

/// Run `cmd` in `cwd` with `env` added to the inherited environment, stream its
/// output (stdout and stderr merged) to the console, and keep it for skip
/// detection. A program that cannot be found is exit code 127 with the error
/// text as output. On POSIX the command is started in its own process group
/// (the original started a new session) and the whole group is killed at the
/// timeout; elsewhere only the started process is killed.
pub fn run_one(cmd: &[String], cwd: &Path, env: &[(String, String)], timeout: i64) -> Result<(Rc, String), CiError> {
    let Some(program) = cmd.first() else {
        return Err(CiError::Failed("empty command".into()));
    };
    let (reader, writer) = std::io::pipe().map_err(|e| failed("pipe", e))?;
    let spawned = {
        let mut command = Command::new(program);
        command.args(&cmd[1..]).current_dir(cwd).envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())));
        command.stdout(writer.try_clone().map_err(|e| failed("pipe", e))?).stderr(writer);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        command.spawn()
        // `command` (and with it this process's copies of the write end) is dropped here.
    };
    let child = match spawned {
        Ok(child) => child,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok((Rc::Code(127), e.to_string())),
        Err(e) => return Err(failed(program, e)),
    };
    let pid = child.id();
    let child = Arc::new(Mutex::new(child));
    let timed_out = Arc::new(AtomicBool::new(false));
    let (cancel, cancelled) = mpsc::channel::<()>();
    let timer = {
        let (child, timed_out) = (Arc::clone(&child), Arc::clone(&timed_out));
        let wait = Duration::from_secs(timeout.max(0) as u64);
        std::thread::spawn(move || {
            if cancelled.recv_timeout(wait) == Err(mpsc::RecvTimeoutError::Timeout) {
                timed_out.store(true, Ordering::SeqCst);
                kill_started(&child, pid);
            }
        })
    };

    let mut output = String::new();
    let mut reader = BufReader::new(reader);
    let mut raw = Vec::new();
    let stdout = std::io::stdout();
    loop {
        raw.clear();
        match reader.read_until(b'\n', &mut raw) {
            Ok(0) | Err(_) => break,
            Ok(_) => {
                let line = String::from_utf8_lossy(&raw).replace("\r\n", "\n");
                let mut lock = stdout.lock();
                let _ = lock.write_all(line.as_bytes());
                let _ = lock.flush();
                output.push_str(&line);
            }
        }
    }
    let status = loop {
        let polled = child.lock().map_err(|_| CiError::Failed("child lock poisoned".into()))?.try_wait();
        match polled {
            Ok(Some(status)) => break status,
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(e) => return Err(failed(program, e)),
        }
    };
    drop(cancel);
    let _ = timer.join();
    if timed_out.load(Ordering::SeqCst) {
        return Ok((Rc::Timeout, output));
    }
    #[cfg(unix)]
    let code = {
        use std::os::unix::process::ExitStatusExt;
        status.code().or(status.signal().map(|s| -s)).unwrap_or(-1)
    };
    #[cfg(not(unix))]
    let code = status.code().unwrap_or(-1);
    Ok((Rc::Code(code), output))
}

fn field<'a>(item: &'a J, key: &str) -> Result<&'a str, CiError> {
    item.get(key).and_then(J::as_str).ok_or_else(|| CiError::Failed(format!("plan item has no string {key:?}")))
}

fn strings(v: Option<&J>, what: &str) -> Result<Vec<String>, CiError> {
    v.and_then(J::as_arr)
        .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_string)).collect::<Option<Vec<_>>>())
        .ok_or_else(|| CiError::Failed(format!("plan item has no list of strings {what:?}")))
}

/// Runs one command: (command, added environment, timeout seconds).
pub type Runner<'a> = &'a mut dyn FnMut(&[String], &[(String, String)], i64) -> Result<(Rc, String), CiError>;

/// `run` with the checkout step and the command runner supplied by the caller.
/// Runs the plan items whose toolchain is in `args.toolchains`, in plan order;
/// once a `lake` item has not passed, later Lean items are NOT_RUN. Writes
/// `results-<sorted toolchains>.json` and returns 0 when every result is PASS
/// (also when no item was selected: the caller, run.ps1, compares the results
/// with the plan), else 1.
pub fn run_with(
    args: &RunArgs,
    paths: &Paths,
    sync_fn: &mut dyn FnMut(&Paths, &str) -> Result<(), CiError>,
    runner: Runner,
) -> Result<i32, CiError> {
    let res = load_plan(&paths.out, &args.sha)?;
    sync_fn(paths, &args.sha)?;
    let want: BTreeSet<&str> = args.toolchains.split(',').collect();
    let mut base_env: Vec<(String, String)> = Vec::new();
    if std::env::var_os("CARGO_TARGET_DIR").is_none() {
        base_env.push(("CARGO_TARGET_DIR".into(), DEFAULT_CARGO_TARGET_DIR.into()));
    }
    let items = res.get("plan").and_then(J::as_arr).ok_or_else(|| CiError::Failed("plan.json has no plan list".into()))?;
    let mut results: Vec<J> = Vec::new();
    let mut all_pass = true;
    let mut lake_ok = true;
    for item in items {
        let toolchain = field(item, "toolchain")?;
        if !want.contains(toolchain) {
            continue;
        }
        let t0 = Instant::now();
        let check = field(item, "check")?;
        let why = strings(item.get("why"), "why")?;
        println!("\n=== {check}  ({})", why.iter().take(2).cloned().collect::<Vec<_>>().join("; "));
        let _ = std::io::stdout().flush();
        let kind = field(item, "kind")?;
        let (status, rc) = if toolchain == "lean" && kind != "lake" && !lake_ok {
            ("NOT_RUN", None)
        } else {
            let mut env = base_env.clone();
            match item.get("env") {
                None => {}
                Some(J::Obj(pairs)) => {
                    for (k, v) in pairs {
                        let v = v.as_str().ok_or_else(|| CiError::Failed(format!("plan item env {k:?} is not a string")))?;
                        env.push((k.clone(), v.to_string()));
                    }
                }
                Some(_) => return Err(CiError::Failed("plan item env is not an object".into())),
            }
            if toolchain == "lean" {
                // same strictness as the hosted Lean job
                env.extend(STRICT_LEAN_ENV.iter().map(|(k, v)| (k.to_string(), v.to_string())));
            }
            let cmd = strings(item.get("cmd"), "cmd")?;
            let (rc, output) = runner(&cmd, &env, args.timeout)?;
            let status = classify(rc, &output, args.allow_skip.iter().any(|c| c == check));
            if kind == "lake" && status != "PASS" {
                lake_ok = false;
            }
            (status, Some(rc))
        };
        let seconds = format!("{:.1}", t0.elapsed().as_secs_f64());
        let rc_json = match rc {
            None => J::Null,
            Some(Rc::Code(c)) => J::from(c),
            Some(Rc::Timeout) => J::from("TIMEOUT"),
        };
        let rc_text = rc.map_or("None".to_string(), |r| r.to_string());
        println!("--- {status} {check} rc={rc_text} {seconds}s");
        let _ = std::io::stdout().flush();
        all_pass &= status == "PASS";
        results.push(jobj! { "check" => check, "status" => status, "rc" => rc_json, "seconds" => J::Num(seconds) });
    }
    let name = format!("results-{}.json", want.iter().copied().collect::<Vec<_>>().join("-"));
    let path = paths.out.join(name);
    let body = jobj! { "sha" => args.sha.as_str(), "results" => results };
    std::fs::write(&path, body.dumps(Some(1), false)).map_err(|e| failed(path.display(), e))?;
    Ok(if all_pass { 0 } else { 1 })
}

pub fn run(args: &RunArgs, paths: &Paths) -> Result<i32, CiError> {
    let work = paths.work.clone();
    run_with(args, paths, &mut sync, &mut |cmd, env, timeout| run_one(cmd, &work, env, timeout))
}

// ---------------------------------------------------------------- entry

/// The whole program: exit code 0 or 1 from the mode, 2 for a usage error, 3
/// when the run is refused (lock held, plan or checkout for another commit).
pub fn main_with(args: &[String], paths: &Paths) -> i32 {
    let mode = match parse_args(args) {
        Ok(Mode::Help) => {
            println!("{USAGE}");
            return 0;
        }
        Ok(mode) => mode,
        Err(message) => {
            eprintln!("{USAGE}\nci_entry: error: {message}");
            return 2;
        }
    };
    let outcome = acquire_lock(&paths.lock).and_then(|_lock| match &mode {
        Mode::Plan(a) => plan(a, paths),
        Mode::Run(a) => run(a, paths),
        Mode::Help => Ok(0),
    });
    match outcome {
        Ok(code) => code,
        Err(CiError::Refused(message)) => {
            eprintln!("local CI refused: {message}");
            3
        }
        Err(CiError::Failed(message)) => {
            eprintln!("local CI error: {message}");
            1
        }
    }
}
