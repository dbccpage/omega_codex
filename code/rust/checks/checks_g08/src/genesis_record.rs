//! Verify the preserved Genesis study record without network calls or writes.
//!
//! What is checked: the migration inventory against the archive bytes (sizes, SHA-256, and
//! that the inventory lists exactly the files present); the two SHA256SUMS manifests; the 25
//! prompts of the source protocol against the plan and ledger; every request and response
//! file against the ledger hashes; conversation isolation (each request carries exactly the
//! history of its own chat); settings, model, provider and completion of every call; the
//! report `answers.md` against a reconstruction from the plan and the responses; the saved
//! conversations; audit and source-chat coverage counts; the inventory and archive against
//! the first published Git snapshot; and the absence of credential-shaped strings and
//! `.env` files under the root. That last scan leaves out `.git`, directories marked as build
//! caches by a `CACHEDIR.TAG` file, and the paths git ignores (`git ls-files --ignored`): a
//! git-ignored file, such as a local `.env`, is not in the repository.
//!
//! Three small finite checks are kept with their original scope: exclusive-or commutes on
//! the four bit pairs, each of three axioms can be deleted with the other two holding in a
//! stated countermodel, and one parity example. The earlier version also compared a literal
//! "reset" tuple with an identical literal; that comparison could not fail and is not carried.

use crate::pyjson::J;
use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const ANCHOR_COMMIT: &str = "1864f8671706b0aa82db2dff8feeec29d440c2fc";
pub const ANCHORED_ARCHIVE_REL: &str = "evidence/seed_audit_2026-11-01";
pub const ARCHIVE_REL: &str = "dag/derivations/01_pregenesis/der_20_seed_audit/seed_audit_2026-11-01";
pub const INVENTORY_REL: &str = "dag/derivations/01_pregenesis/der_20_seed_audit/migration_inventory.json";

/// The frozen inventory uses the archive's first-publication path.
fn archive_member(published_path: &str) -> Result<&Path, String> {
    use std::path::Component;
    let member = Path::new(published_path)
        .strip_prefix(ANCHORED_ARCHIVE_REL)
        .map_err(|_| "Unsafe inventory path")?;
    check(
        !member.as_os_str().is_empty()
            && member.components().all(|part| matches!(part, Component::Normal(_))),
        "Unsafe inventory path",
    )?;
    Ok(member)
}

fn check(condition: bool, message: impl Into<String>) -> Result<(), String> {
    if condition {
        Ok(())
    } else {
        Err(message.into())
    }
}

fn read_bytes(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// Text with CRLF and lone CR read as LF, as a text-mode read does.
pub fn read_text(path: &Path) -> Result<String, String> {
    let text = String::from_utf8(read_bytes(path)?).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
}

fn read_json(path: &Path) -> Result<Value, String> {
    serde_json::from_str(&read_text(path)?).map_err(|e| format!("{}: {e}", path.display()))
}

fn canonical(path: &Path) -> Result<PathBuf, String> {
    std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn str_of<'a>(v: &'a Value, what: &str) -> Result<&'a str, String> {
    v.as_str().ok_or_else(|| format!("{what} is not a string"))
}

/// Check one SHA256SUMS manifest; returns its number of lines.
fn manifest(directory: &Path) -> Result<usize, String> {
    let text = read_text(&directory.join("SHA256SUMS"))?;
    let base = canonical(directory)?;
    let mut count = 0;
    for line in text.lines() {
        let (expected, relative) = line.split_once("  ").ok_or("Malformed manifest line")?;
        let path = directory.join(relative);
        check(canonical(&path)?.starts_with(&base), "Unsafe manifest path")?;
        check(sha256_hex(&read_bytes(&path)?) == expected, format!("Manifest mismatch: {relative}"))?;
        count += 1;
    }
    Ok(count)
}

/// Reproduce the frozen runner's report without executing that runner.
pub fn expected_report(entries: &[Value], responses: &[Value]) -> Result<Vec<u8>, String> {
    let mut lines: Vec<String> = vec![
        "# Genesis seed experiment — GPT-6.1 Sol via OpenRouter".into(),
        String::new(),
        format!("Completed answers: {}/25. Conversations: 9.", responses.len()),
        String::new(),
        "Prompts and answers below are verbatim. Model: `openai/gpt-6.1-sol`; reasoning: medium; maximum completion tokens: 16000. Each conversation has its own history. No added system prompt. This is an API adaptation of the supplied DeepSeek run sheet.".into(),
        String::new(),
    ];
    for (entry, response) in entries.iter().zip(responses) {
        let mut label = format!("Round {}, chat {}", entry["round"], entry["chat"]);
        let seed = &entry["seed"];
        let seed_text = match seed {
            Value::String(s) => s.clone(),
            Value::Null | Value::Bool(false) => String::new(),
            other => other.to_string(),
        };
        if !seed_text.is_empty() {
            label += &format!(", {seed_text}");
        }
        let prompt = str_of(&entry["prompt"], "plan prompt")?.trim_end_matches(['\r', '\n']);
        let answer = str_of(&response["choices"][0]["message"]["content"], "answer")?;
        lines.extend([
            format!("## {label}"),
            String::new(),
            "### Prompt".into(),
            String::new(),
            "```text".into(),
            prompt.to_string(),
            "```".into(),
            String::new(),
            "### Answer".into(),
            String::new(),
            answer.to_string(),
            String::new(),
        ]);
    }
    // The original Windows runner wrote CRLF, independent of this verifier host.
    Ok(lines.join("\n").replace('\n', "\r\n").into_bytes())
}

fn git_show(spec: &str) -> Result<Vec<u8>, String> {
    let out = Command::new("git")
        .arg("show")
        .arg(spec)
        .current_dir(repo_root())
        .output()
        .map_err(|e| format!("git: {e}"))?;
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err("First-publication anchor unavailable; fetch full Git history".into())
    }
}

/// Bind the inventory and archive to the first published Git snapshot.
pub fn verify_anchor(root: &Path) -> Result<usize, String> {
    let anchored = git_show(&format!("{ANCHOR_COMMIT}:migration_inventory.json"))?;
    check(
        read_text(&root.join(INVENTORY_REL))?.into_bytes() == anchored,
        "First-publication inventory anchor mismatch",
    )?;
    let inventory: Value = serde_json::from_slice(&anchored).map_err(|e| e.to_string())?;
    let entries = inventory["files"].as_array().ok_or("anchored inventory has no files")?;
    for entry in entries {
        let published = str_of(&entry["path"], "inventory path")?;
        let member = archive_member(published)?;
        check(
            Some(sha256_hex(&read_bytes(&root.join(ARCHIVE_REL).join(member))?).as_str()) == entry["sha256"].as_str(),
            format!("First-publication archive anchor mismatch: {published}"),
        )?;
    }
    Ok(entries.len())
}

/// Files under `dir`. With `repository_scan`, directories named `.git` are left out, and so
/// are directories that hold a `CACHEDIR.TAG` file (the convention by which build tools mark
/// their output caches, cargo's `target` among them): build output is not the record, can be
/// many gigabytes, and is being rewritten while a build runs.
fn walk_files(dir: &Path, repository: Option<(&Path, &BTreeSet<String>)>, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if repository.is_some() && dir.join("CACHEDIR.TAG").is_file() {
        return Ok(());
    }
    let rd = match std::fs::read_dir(dir) {
        Ok(rd) => rd,
        // A directory removed while the walk runs (a build's temporary directory) is not part
        // of the record.
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    for item in rd {
        let item = item.map_err(|e| e.to_string())?;
        let path = item.path();
        if let Some((root, ignored)) = repository {
            if item.file_name() == ".git" || is_git_ignored(root, &path, ignored) {
                continue;
            }
        }
        if path.is_dir() {
            walk_files(&path, repository, out)?;
        } else if path.is_file() {
            out.push(path);
        }
    }
    Ok(())
}


/// The paths under `root` that git ignores (`.gitignore`, `.git/info/exclude`, the global
/// excludes file), relative to `root` with `/` separators; an ignored directory is listed
/// once, with a trailing `/`. A git-ignored file is not in the repository, so the
/// credential scan does not read it. Empty when `root` is not the top level of a git work
/// tree (a copied record, for instance): then every file is scanned.
pub fn git_ignored_paths(root: &Path) -> Result<BTreeSet<String>, String> {
    let git = |args: &[&str]| Command::new("git").arg("-C").arg(root).args(args).output();
    let top = match git(&["rev-parse", "--show-toplevel"]) {
        Ok(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).trim().to_string(),
        _ => return Ok(BTreeSet::new()),
    };
    match (std::fs::canonicalize(&top), std::fs::canonicalize(root)) {
        (Ok(a), Ok(b)) if a == b => {}
        _ => return Ok(BTreeSet::new()),
    }
    let out = git(&["ls-files", "-z", "--others", "--ignored", "--exclude-standard", "--directory"])
        .map_err(|e| format!("git: {e}"))?;
    if !out.status.success() {
        return Err(format!("git ls-files: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(out.stdout.split(|b| *b == 0).filter(|p| !p.is_empty()).map(|p| String::from_utf8_lossy(p).into_owned()).collect())
}

/// True when `path` (under `root`) is one of `ignored` or lies in an ignored directory.
fn is_git_ignored(root: &Path, path: &Path, ignored: &BTreeSet<String>) -> bool {
    if ignored.is_empty() {
        return false;
    }
    let Ok(rel) = path.strip_prefix(root) else { return false };
    let rel: Vec<String> = rel.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    (1..=rel.len()).any(|n| {
        let prefix = rel[..n].join("/");
        (n == rel.len() && ignored.contains(&prefix)) || ignored.contains(&format!("{prefix}/"))
    })
}
const CREDENTIAL_PREFIXES: [&[u8]; 4] = [b"sk-or-v1-", b"sk-proj-", b"ghp_", b"github_pat_"];

/// True when the bytes hold one of the credential prefixes followed by at least 20
/// characters of `[A-Za-z0-9_-]`.
pub fn has_credential_shape(data: &[u8]) -> bool {
    let tail_ok = |rest: &[u8]| {
        rest.len() >= 20 && rest[..20].iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'-')
    };
    for i in 0..data.len() {
        if data[i] != b's' && data[i] != b'g' {
            continue;
        }
        for prefix in CREDENTIAL_PREFIXES {
            if data[i..].starts_with(prefix) && tail_ok(&data[i + prefix.len()..]) {
                return true;
            }
        }
    }
    false
}

/// The prompts of the source protocol: the bodies of the fenced blocks that open with a
/// line "```text" and close at the next line that starts with "```".
pub fn protocol_prompts(source: &str) -> Vec<String> {
    let mut prompts = Vec::new();
    let mut pos = 0;
    let at_line_start = |i: usize| i == 0 || source.as_bytes()[i - 1] == b'\n';
    while pos <= source.len() {
        let Some(found) = source[pos..].find("```text") else { break };
        let open = pos + found;
        let after = open + "```text".len();
        let body_start = if source[after..].starts_with("\r\n") {
            after + 2
        } else if source[after..].starts_with('\n') {
            after + 1
        } else {
            pos = open + 1;
            continue;
        };
        if !at_line_start(open) {
            pos = open + 1;
            continue;
        }
        // the closing fence: the first "```" at a line start at or after the body start
        let mut search = body_start;
        let mut close = None;
        while let Some(f) = source[search..].find("```") {
            if at_line_start(search + f) {
                close = Some(search + f);
                break;
            }
            search += f + 1;
        }
        let Some(close) = close else { break };
        prompts.push(source[body_start..close].to_string());
        pos = close + 3;
    }
    prompts
}

fn cmp_json_order(a: &Value, b: &Value) -> Option<std::cmp::Ordering> {
    match (a, b) {
        (Value::String(x), Value::String(y)) => Some(x.cmp(y)),
        (Value::Number(x), Value::Number(y)) => x.as_f64()?.partial_cmp(&y.as_f64()?),
        _ => None,
    }
}

/// Verify the record under `root`; the Git anchor is always read from this repository.
pub fn verify(root: &Path) -> Result<J, String> {
    let root = canonical(root)?;
    let archive = root.join(ARCHIVE_REL);
    let run = archive.join("run");
    let archive_real = canonical(&archive)?;
    let inventory = read_json(&root.join(INVENTORY_REL))?;
    let mut paths = BTreeSet::new();
    for entry in inventory["files"].as_array().ok_or("inventory has no files")? {
        let relative = str_of(&entry["path"], "inventory path")?;
        let path = archive.join(archive_member(relative)?);
        check(canonical(&path)?.starts_with(&archive_real), "Unsafe inventory path")?;
        let data = read_bytes(&path)?;
        check(
            Some(data.len() as u64) == entry["bytes"].as_u64() && Some(sha256_hex(&data).as_str()) == entry["sha256"].as_str(),
            format!("Inventory mismatch: {relative}"),
        )?;
        check(paths.insert(path), format!("Duplicate inventory path: {relative}"))?;
    }
    let mut files = Vec::new();
    walk_files(&archive, None, &mut files)?;
    let actual: BTreeSet<_> = files.into_iter().collect();
    check(paths == actual, "Imported file inventory is incomplete")?;
    let manifest_counts = [manifest(&archive)?, manifest(&run)?];

    let source = read_bytes(&run.join("source_protocol.md"))?;
    let source_text = String::from_utf8(source.clone()).map_err(|e| e.to_string())?;
    let prompts = protocol_prompts(source_text.strip_prefix('\u{feff}').unwrap_or(&source_text));
    let plan = read_json(&run.join("plan.json"))?;
    let ledger = read_json(&run.join("ledger.json"))?;
    let entries = plan["entries"].as_array().ok_or("plan has no entries")?;
    let rows = ledger.as_array().ok_or("ledger is not a list")?;
    check(Some(sha256_hex(&source).as_str()) == plan["source_sha256"].as_str(), "Protocol hash mismatch")?;
    check(prompts.len() == 25 && rows.len() == 25 && entries.len() == 25, "Expected 25 calls")?;
    check(read_json(&run.join("status.json"))?["status"] == "complete", "Incomplete execution")?;
    let calls = std::fs::read_dir(run.join("calls")).map_err(|e| e.to_string())?.count();
    check(calls == 50, "Unexpected call evidence")?;

    let mut rounds: Vec<u64> = (1..7).flat_map(|r| [r; 4]).collect();
    rounds.push(7);
    let mut chats: Vec<u64> = (1..5).collect();
    for _ in 0..5 {
        chats.extend(5..9);
    }
    chats.push(9);
    let mut histories: Vec<Vec<Value>> = vec![Vec::new(); 10]; // index = chat number
    let mut previous: Option<Value> = None;
    let report_bytes = read_bytes(&run.join("answers.md"))?;
    let report = String::from_utf8(report_bytes.clone()).map_err(|e| e.to_string())?;
    let mut responses = Vec::new();
    for (idx, prompt) in prompts.iter().enumerate() {
        let (i, rnd, chat) = (idx as u64 + 1, rounds[idx], chats[idx]);
        let (entry, row) = (&entries[idx], &rows[idx]);
        for record in [entry, row] {
            check(
                (record["sequence"].as_u64(), record["round"].as_u64(), record["chat"].as_u64()) == (Some(i), Some(rnd), Some(chat)),
                "Sequence mismatch",
            )?;
            check(record["prompt_sha256"].as_str() == Some(sha256_hex(prompt.as_bytes()).as_str()), "Prompt hash mismatch")?;
        }
        check(entry["prompt"].as_str() == Some(prompt.as_str()), "Prompt text mismatch")?;
        let stem = format!("{i:02}_round{rnd}_chat{chat}");
        let req_bytes = read_bytes(&run.join("calls").join(format!("{stem}.request.json")))?;
        let res_bytes = read_bytes(&run.join("calls").join(format!("{stem}.response.json")))?;
        check(Some(sha256_hex(&req_bytes).as_str()) == row["request_sha256"].as_str(), "Request hash mismatch")?;
        check(Some(sha256_hex(&res_bytes).as_str()) == row["response_sha256"].as_str(), "Response hash mismatch")?;
        let request: Value = serde_json::from_slice(&req_bytes).map_err(|e| e.to_string())?;
        let response: Value = serde_json::from_slice(&res_bytes).map_err(|e| e.to_string())?;
        let mut expected = histories[chat as usize].clone();
        expected.push(serde_json::json!({"role": "user", "content": prompt}));
        check(request["messages"] == Value::Array(expected.clone()), "Conversation isolation mismatch")?;
        let mut settings = request.as_object().cloned().ok_or("request is not an object")?;
        settings.remove("messages");
        check(Value::Object(settings) == plan["settings"], "Settings mismatch")?;
        check(request["model"] == "openai/gpt-6.1-sol" && response["model"] == "openai/gpt-6.1-sol", "Model mismatch")?;
        check(response["provider"] == "OpenAI", "Provider mismatch")?;
        let choice = &response["choices"][0];
        check(choice["finish_reason"] == "stop", "Incomplete response")?;
        let answer = choice["message"]["content"].as_str().unwrap_or("");
        check(!answer.trim().is_empty(), "Empty answer")?;
        expected.push(serde_json::json!({"role": "assistant", "content": answer}));
        histories[chat as usize] = expected;
        if let Some(prev) = &previous {
            check(
                matches!(cmp_json_order(&row["started_at"], prev), Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)),
                "Calls overlap or reorder",
            )?;
        }
        previous = Some(row["completed_at"].clone());
        responses.push(response);
    }
    check(
        report_bytes == expected_report(entries, &responses)?,
        "Report mismatch: prompt/answer association or document text changed",
    )?;
    let saved: serde_json::Map<String, Value> =
        (1..10).map(|c| (c.to_string(), Value::Array(histories[c].clone()))).collect();
    check(Value::Object(saved) == read_json(&run.join("conversations.json"))?, "Saved history mismatch")?;
    check(
        (1..10).map(|c| histories[c].len()).collect::<Vec<_>>() == [2, 2, 2, 2, 10, 10, 10, 10, 2],
        "Conversation lengths mismatch",
    )?;
    check(report.split('\n').filter(|l| l.starts_with("## Round ")).count() == 25, "Report coverage mismatch")?;
    let audit = read_text(&archive.join("audit.md"))?;
    check(audit.lines().filter(|l| l.starts_with("| [R")).count() == 25, "Audit coverage mismatch")?;
    let chat_doc = read_json(&archive.join("prompt_development_chat.json"))?;
    let source_chat = &chat_doc["source"];
    let has_more = match &source_chat["page"]["hasMore"] {
        Value::Bool(b) => *b,
        Value::Null => false,
        _ => true,
    };
    check(source_chat["turns"].as_array().map(|t| t.len()) == Some(4) && !has_more, "Source chat scope mismatch")?;

    // Independent finite checks, preserving their original scope.
    let mut binary_cases = 0;
    for a in 0..2u8 {
        for b in 0..2u8 {
            check(a ^ b == b ^ a, "Swap failed")?;
            binary_cases += 1;
        }
    }
    check((0 ^ 0) != (0 ^ 1), "Reset example failed")?;
    let mut deletion_countermodels = 0;
    for (deleted, zero, one, output) in [("a", 0, 1, 1), ("p", 0, 1, 0), ("neq", 0, 0, 0)] {
        let axioms = [("a", output == zero), ("p", output == one), ("neq", zero != one)];
        check(axioms.iter().filter(|(k, _)| *k != deleted).all(|(_, v)| *v), "Countermodel failed")?;
        deletion_countermodels += 1;
    }
    check((2 % 2) != (2 > 0) as i32, "Parity scope example failed")?;

    let anchor_files = verify_anchor(&root)?;

    // Reject accidental plaintext credentials without displaying candidate values.
    let mut everything = Vec::new();
    let ignored = git_ignored_paths(&root)?;
    walk_files(&root, Some((&root, &ignored)), &mut everything)?;
    for path in &everything {
        let name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        check(name != ".env" && name != ".env.local", "Credential file in repository")?;
        match std::fs::read(path) {
            Ok(data) => check(!has_credential_shape(&data), format!("Potential credential in {name}"))?,
            // a file removed while the walk runs is not part of the record
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{}: {e}", path.display())),
        }
    }
    Ok(crate::jobj! {
        "verified" => true, "imported_files" => paths.len(),
        "manifest_entries" => manifest_counts.to_vec(), "answers" => 25,
        "conversations" => 9, "audit_rows" => 25,
        "binary_cases" => binary_cases, "deletion_countermodels" => deletion_countermodels,
        "network_calls" => 0, "anchor_commit" => ANCHOR_COMMIT,
        "anchored_files" => anchor_files,
    })
}
