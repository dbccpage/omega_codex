//! Provider channel closure for PFP Rust sources. AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn rust_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap();
        if path.is_dir() {
            if name != "target" && name != "tests" && !name.starts_with('.') {
                sources(&path, out);
            }
        } else if name.ends_with(".rs") {
            out.push(path);
        }
    }
}

fn census(needle: &str) -> BTreeMap<String, usize> {
    census_in(&rust_root(), needle)
}

fn census_in(root: &Path, needle: &str) -> BTreeMap<String, usize> {
    let mut files = Vec::new();
    sources(root, &mut files);
    let mut found = BTreeMap::new();
    for path in files {
        let text = fs::read_to_string(&path).unwrap();
        let count = text.matches(needle).count();
        if count > 0 {
            let rel = path
                .strip_prefix(root)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            found.insert(rel, count);
        }
    }
    found
}

fn pinned(rows: &[(&str, usize)]) -> BTreeMap<String, usize> {
    rows.iter()
        .map(|(path, n)| ((*path).to_owned(), *n))
        .collect()
}

#[test]
fn provider_constructors_are_pinned_per_file() {
    assert_eq!(
        census("VerifiedHttpClient::new("),
        pinned(&[
            ("pfp/src/adversary_host.rs", 1),
            ("pfp/src/anthropic_host.rs", 1)
        ])
    );
    assert_eq!(
        census("OpenRouterTransport::new("),
        pinned(&[("pfp/src/adversary_host.rs", 1)])
    );
    assert_eq!(
        census("AnthropicMessagesTransport::new("),
        pinned(&[("pfp/src/anthropic_host.rs", 1)])
    );
    assert_eq!(
        census("reqwest::"),
        pinned(&[("core_adversary/src/providers/transport.rs", 3)])
    );
    for crate_name in ["ureq::", "hyper::", "isahc::", "surf::"] {
        assert_eq!(census(crate_name), BTreeMap::new(), "{crate_name}");
    }
}

#[test]
fn every_routed_executor_literal_is_wrapped_by_pfp() {
    assert_eq!(
        census("RoutedSeatExecutor {"),
        pinned(&[("pfp/src/adversary_host.rs", 1)])
    );
    assert_eq!(
        census("PfpSeatExecutor {"),
        pinned(&[("pfp/src/adversary_host.rs", 1)])
    );
    let text = fs::read_to_string(rust_root().join("pfp/src/adversary_host.rs")).unwrap();
    for (at, _) in text.match_indices("RoutedSeatExecutor {") {
        let before: String = text[..at]
            .chars()
            .rev()
            .take(160)
            .collect::<String>()
            .chars()
            .rev()
            .collect();
        let compact: String = before.split_whitespace().collect();
        assert!(
            compact.ends_with("PfpSeatExecutor{inner:"),
            "unwrapped RoutedSeatExecutor at byte {at}"
        );
    }
}

#[test]
fn the_census_sees_a_planted_constructor_and_skips_tests_and_target() {
    let root = tempfile::tempdir().unwrap();
    for dir in ["probe/src/deep", "probe/tests", "target/debug"] {
        fs::create_dir_all(root.path().join(dir)).unwrap();
        fs::write(
            root.path().join(dir).join("p.rs"),
            "let _ = VerifiedHttpClient::new(t);\n",
        )
        .unwrap();
    }
    assert_eq!(
        census_in(root.path(), "VerifiedHttpClient::new("),
        pinned(&[("probe/src/deep/p.rs", 1)])
    );
}
