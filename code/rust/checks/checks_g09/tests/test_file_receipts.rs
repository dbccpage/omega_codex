//! Every tracked file under `dag/derivations` has a receipt row in
//! `dag/derivations/FILE_RECEIPTS.tsv`, and the recorded hash is the hash of the file now.
//!
//! The hash is SHA-256 of the file with CRLF line endings turned into LF, so a checkout
//! with either line ending gives the same value. A file that is added, removed or changed
//! without its row being updated fails this test. The row also says who added the file,
//! when, who read it, what was found and why it is there; this test checks only the
//! path set, the column count and the hash.

use codex_check_common::sha256_hex;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const MANIFEST: &str = "dag/derivations/FILE_RECEIPTS.tsv";
const COLUMNS: usize = 14;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").canonicalize().expect("repository root")
}

fn lf_sha256(bytes: &[u8]) -> String {
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' && i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
            i += 1;
            continue;
        }
        out.push(bytes[i]);
        i += 1;
    }
    sha256_hex(&out)
}

fn tracked_files(root: &Path) -> Option<Vec<String>> {
    let out = Command::new("git")
        .args(["ls-files", "-z", "--", "dag/derivations"])
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let mut files: Vec<String> = out
        .stdout
        .split(|b| *b == 0)
        .filter(|s| !s.is_empty())
        .map(|s| String::from_utf8_lossy(s).into_owned())
        .filter(|p| p != MANIFEST)
        .collect();
    files.sort();
    Some(files)
}

fn rows(root: &Path) -> BTreeMap<String, Vec<String>> {
    let text = std::fs::read_to_string(root.join(MANIFEST)).expect("FILE_RECEIPTS.tsv is readable");
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("header").split('\t').collect();
    assert_eq!(header.len(), COLUMNS, "header has {COLUMNS} columns");
    assert_eq!(header[0], "path");
    assert_eq!(header[1], "sha256_lf");
    let mut map = BTreeMap::new();
    for (n, line) in lines.enumerate() {
        if line.is_empty() {
            continue;
        }
        let cols: Vec<String> = line.split('\t').map(str::to_string).collect();
        assert_eq!(cols.len(), COLUMNS, "row {} has {} columns: {line}", n + 2, cols.len());
        assert_eq!(cols[1].len(), 64, "row {} hash is 64 hex digits", n + 2);
        assert!(map.insert(cols[0].clone(), cols).is_none(), "duplicate row for {line}");
    }
    map
}

#[test]
fn every_tracked_file_has_a_current_receipt() {
    let root = repo_root();
    let Some(files) = tracked_files(&root) else {
        eprintln!("git is not available; the receipt set check needs the tracked file list");
        return;
    };
    let rows = rows(&root);
    let missing: Vec<&String> = files.iter().filter(|f| !rows.contains_key(*f)).collect();
    let extra: Vec<&String> = rows.keys().filter(|p| files.binary_search(p).is_err()).collect();
    assert!(missing.is_empty(), "{} tracked files have no receipt row, e.g. {:?}", missing.len(), &missing[..missing.len().min(5)]);
    assert!(extra.is_empty(), "{} receipt rows name no tracked file, e.g. {:?}", extra.len(), &extra[..extra.len().min(5)]);
    let mut stale = Vec::new();
    for f in &files {
        let bytes = std::fs::read(root.join(f)).unwrap_or_else(|e| panic!("read {f}: {e}"));
        if lf_sha256(&bytes) != rows[f][1] {
            stale.push(f.clone());
        }
    }
    assert!(stale.is_empty(), "{} receipt hashes are stale, e.g. {:?}", stale.len(), &stale[..stale.len().min(5)]);
}

#[test]
fn a_changed_file_is_caught() {
    let a = lf_sha256(b"one\r\ntwo\n");
    assert_eq!(a, lf_sha256(b"one\ntwo\n"), "CRLF and LF hash alike");
    assert_ne!(a, lf_sha256(b"one\ntwo!\n"), "a changed byte changes the hash");
}
