//! Adversarial checks of custody and prompt/answer association.
use checks_g08::genesis_record as verifier;
use checks_g08::genesis_record::{ANCHORED_ARCHIVE_REL, ARCHIVE_REL as ARCHIVE, INVENTORY_REL};
use checks_g08::lean_mutation::TempDir;
use checks_g08::pyjson::J;
use codex_check_common::{repo_root, sha256_hex};
use std::path::Path;
use std::process::Command;

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for item in std::fs::read_dir(from).unwrap() {
        let item = item.unwrap();
        let dest = to.join(item.file_name());
        if item.path().is_dir() {
            copy_tree(&item.path(), &dest);
        } else {
            std::fs::copy(item.path(), dest).unwrap();
        }
    }
}

/// A private copy of the evidence and the inventory; removed when the guard is dropped.
fn copied_record() -> TempDir {
    let tmp = TempDir::new("genesis");
    copy_tree(&repo_root().join(ARCHIVE), &tmp.path().join(ARCHIVE));
    std::fs::copy(repo_root().join(INVENTORY_REL), tmp.path().join(INVENTORY_REL)).unwrap();
    tmp
}

/// Make the manifests and the inventory agree with the (altered) bytes again.
fn regenerate_hashes(root: &Path) {
    let archive = root.join(ARCHIVE);
    for directory in [archive.join("run"), archive.clone()] {
        let manifest = directory.join("SHA256SUMS");
        let mut lines = Vec::new();
        for line in verifier::read_text(&manifest).unwrap().lines() {
            let (_, relative) = line.split_once("  ").unwrap();
            let digest = sha256_hex(&std::fs::read(directory.join(relative)).unwrap());
            lines.push(format!("{digest}  {relative}"));
        }
        std::fs::write(&manifest, lines.join("\n") + "\n").unwrap();
    }
    let inventory_path = root.join(INVENTORY_REL);
    let mut inventory = J::parse(&verifier::read_text(&inventory_path).unwrap()).unwrap();
    for entry in inventory.get_mut("files").unwrap().as_arr_mut().unwrap() {
        let published = Path::new(entry["path"].as_str().unwrap());
        let data = std::fs::read(root.join(ARCHIVE).join(published.strip_prefix(ANCHORED_ARCHIVE_REL).unwrap())).unwrap();
        entry.set("bytes", data.len());
        entry.set("sha256", sha256_hex(&data));
    }
    std::fs::write(&inventory_path, inventory.dumps(Some(2), false) + "\n").unwrap();
}

fn append(path: &Path, extra: &[u8]) {
    let mut data = std::fs::read(path).unwrap();
    data.extend_from_slice(extra);
    std::fs::write(path, data).unwrap();
}

fn git(args: &[&str]) -> Vec<u8> {
    let out = Command::new("git").args(args).current_dir(repo_root()).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    out.stdout
}

#[test]
fn test_current_record() {
    let result = verifier::verify(&repo_root()).unwrap();
    assert_eq!(result["verified"], J::Bool(true));
    assert_eq!(result["anchored_files"].as_i64(), Some(76));
}

#[test]
fn test_changed_evidence_rejected() {
    let root = copied_record();
    append(&root.path().join(ARCHIVE).join("run/answers.md"), b"altered");
    let err = verifier::verify(root.path()).unwrap_err();
    assert!(err.contains("Inventory mismatch"), "{err}");
}

#[test]
fn test_swapped_answers_rejected_even_with_regenerated_hashes() {
    let root = copied_record();
    let run = root.path().join(ARCHIVE).join("run");
    let answer = |name: &str| -> String {
        let v: serde_json::Value = serde_json::from_slice(&std::fs::read(run.join("calls").join(name)).unwrap()).unwrap();
        v["choices"][0]["message"]["content"].as_str().unwrap().to_string()
    };
    let first = answer("01_round1_chat1.response.json");
    let second = answer("02_round1_chat2.response.json");
    let path = run.join("answers.md");
    // the report is CRLF on disk; the swap is done on its text with LF line ends
    let report = verifier::read_text(&path).unwrap();
    assert_eq!(report.matches(&first).count(), 1);
    assert_eq!(report.matches(&second).count(), 1);
    let swapped = report
        .replace(&first, "SWAP_ANSWER_PLACEHOLDER")
        .replace(&second, &first)
        .replace("SWAP_ANSWER_PLACEHOLDER", &second);
    assert_ne!(swapped, report);
    std::fs::write(&path, swapped.replace('\n', "\r\n")).unwrap();
    regenerate_hashes(root.path());
    let err = verifier::verify(root.path()).unwrap_err();
    assert!(err.contains("Report mismatch"), "{err}");
}

#[test]
fn test_rehashed_archive_rejected_by_publication_anchor() {
    let root = copied_record();
    append(&root.path().join(ARCHIVE).join("audit.md"), b"\nChanged assessment.\n");
    regenerate_hashes(root.path());
    let err = verifier::verify(root.path()).unwrap_err();
    assert!(err.contains("First-publication inventory anchor mismatch"), "{err}");
}

#[test]
fn test_inventory_line_endings_are_anchored() {
    let root = copied_record();
    let path = root.path().join(INVENTORY_REL);
    let inventory = verifier::read_text(&path).unwrap();
    let original = std::fs::read(&path).unwrap();
    let crlf = inventory.replace('\n', "\r\n").into_bytes();
    let changed = if original == crlf { inventory.into_bytes() } else { crlf };
    assert_ne!(original, changed);
    std::fs::write(path, changed).unwrap();
    let err = verifier::verify_anchor(root.path()).unwrap_err();
    assert!(err.contains("First-publication inventory anchor mismatch"), "{err}");
}

#[test]
fn test_archive_reconstructs_from_first_publication() {
    let anchor = verifier::ANCHOR_COMMIT;
    let inventory: serde_json::Value =
        serde_json::from_slice(&git(&["show", &format!("{anchor}:migration_inventory.json")])).unwrap();
    let files = inventory["files"].as_array().unwrap();
    let listed = git(&["ls-tree", "-r", "--name-only", anchor, "--", ANCHORED_ARCHIVE_REL]);
    let mut archived: Vec<String> = String::from_utf8(listed).unwrap().lines().map(String::from).collect();
    let mut named: Vec<String> = files.iter().map(|e| e["path"].as_str().unwrap().to_string()).collect();
    archived.sort();
    archived.dedup();
    named.sort();
    named.dedup();
    assert_eq!(archived, named);
    for entry in files {
        let path = entry["path"].as_str().unwrap();
        let data = git(&["show", &format!("{anchor}:{path}")]);
        assert_eq!(Some(sha256_hex(&data).as_str()), entry["sha256"].as_str(), "{path}");
        let member = Path::new(path).strip_prefix(ANCHORED_ARCHIVE_REL).unwrap();
        assert!(data == std::fs::read(repo_root().join(ARCHIVE).join(member)).unwrap(), "{path}: working copy differs from the anchor");
    }
}

/// Needs no record: the shape test for credentials and the prompt extraction on fixed text.
#[test]
fn helpers_on_fixed_text() {
    let key = format!("{}{}", "sk-proj-", "a".repeat(20));
    assert!(verifier::has_credential_shape(format!("x {key} y").as_bytes()));
    assert!(!verifier::has_credential_shape(format!("x {} y", &key[..key.len() - 1]).as_bytes()));
    assert!(!verifier::has_credential_shape(b"ghp_ short, github_pat_ and sk-or-v1- in prose"));
    let doc = "intro\n```text\r\none\r\n```\nmid ```text\n```text\ntwo\n``` inside\nmore\n```\n";
    assert_eq!(verifier::protocol_prompts(doc), ["one\r\n", "two\n"]);
}

fn git_in(dir: &Path, args: &[&str]) {
    let out = Command::new("git").arg("-C").arg(dir).args(args).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// A `.env` that git ignores is not in the repository and is not read; the same file, once
/// git no longer ignores it, is refused. A copy that is not a git work tree is scanned whole.
#[test]
fn test_git_ignored_env_file_is_skipped_and_an_unignored_one_refused() {
    let tmp = copied_record();
    std::fs::write(tmp.path().join(".env"), b"LOCAL_SETTING=1\n").unwrap();
    // not a git work tree: every file is scanned
    assert!(verifier::git_ignored_paths(tmp.path()).unwrap().is_empty());
    assert_eq!(verifier::verify(tmp.path()).unwrap_err(), "Credential file in repository");

    git_in(tmp.path(), &["init", "-q"]);
    std::fs::write(tmp.path().join(".gitignore"), b".env\n").unwrap();
    let ignored = verifier::git_ignored_paths(tmp.path()).unwrap();
    assert!(ignored.contains(".env"), "{ignored:?}");
    assert_eq!(verifier::verify(tmp.path()).unwrap()["verified"], J::Bool(true));

    // an ignored directory is skipped as a whole, a credential shape outside it is still found
    std::fs::create_dir_all(tmp.path().join("local/cache")).unwrap();
    std::fs::write(tmp.path().join("local/cache/.env"), b"X=1\n").unwrap();
    std::fs::write(tmp.path().join(".gitignore"), b".env\nlocal/\n").unwrap();
    assert!(verifier::git_ignored_paths(tmp.path()).unwrap().contains("local/"));
    assert_eq!(verifier::verify(tmp.path()).unwrap()["verified"], J::Bool(true));

    std::fs::write(tmp.path().join(".gitignore"), b"local/\n").unwrap();
    assert_eq!(verifier::verify(tmp.path()).unwrap_err(), "Credential file in repository");
}
