#![forbid(unsafe_code)]

use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    str,
};

const DIR: &str = "dag/derivations/cw_migration/source/documentation";
const EP: &str = "experiments/protocols/economics_protocol.md";
const LP: &str = "experiments/protocols/longitudinal_protocol.md";
const RP: &str = "experiments/protocols/ranking_protocol.md";
const README: &str = "programme/README.md";

struct Row {
    rel: &'static str,
    len: usize,
    sha: &'static str,
    h1: &'static str,
}

const fn row(rel: &'static str, len: usize, sha: &'static str, h1: &'static str) -> Row {
    Row { rel, len, sha, h1 }
}

const ROWS: [Row; 12] = [
    row("experiments/economics.md", 9059,
        "e938b1077cf7cff53b12aec581608bc0e8eae012adc1cf8c37d743626b419bf6",
        "# Controlled economics results"),
    row("experiments/longitudinal.md", 15105,
        "2fb9f9ffa1dbb3dc49d1641cd6f84aa38e64ffdddda770da5fa2147ddca880b5",
        "# Can intelligence stick and grow? Longitudinal results"),
    row(EP, 6598,
        "bfdaff614401dc385e686529c59c2af8179a57f9cb7c9bab3b4b2bad1c3f9056",
        "# Controlled economics benchmark v3"),
    row(LP, 8892,
        "1688ccea361d24d2aa61e48189f5189f6548d561829de2ae242d29abc313b01f",
        "# Longitudinal institutional learning: fixed protocol"),
    row(RP, 11255,
        "d43a60abc356acac504597999c31ee3462b0922f6c32da8d67defdd3725982a2",
        "# Learned observation-proposal ranking protocol — 2026-11-01"),
    row("experiments/ranking.md", 13584,
        "4143be13240f21bb9642f564ef6ed2b548e52f6dcce0401a40a2da8126903f11",
        "# Learned proposal-ranking experiment"),
    row(README, 8268,
        "24f20901452fadee64caf23e76cc12d648587cdf6af15dcb24babb9ed859c6e4",
        "# Can intelligence stick and grow?"),
    row("programme/crosswalk_19l57g1.md", 3484,
        "c22bdb67ad8d40455fdc524359ff69ad280f59f5b93ede071b4395b1c4a57488",
        "# Crosswalk to the 19L57G1 finite core"),
    row("programme/derivation_unit_taxonomy.md", 3022,
        "eb789e5b0fb661bb46221a3ec684ff106bff766a7469bd2271f909344be9ece7",
        "# Derivation-unit taxonomy"),
    row("programme/institution.md", 28288,
        "d9932f001daab51ecd8f6396c056204a0b14cdcacc78cf92ca56942aeb5fa0b8",
        "# Executable institutional reasoning"),
    row("programme/perception_divergence.md", 12184,
        "5cc14c12772bb4c0147c616d1c1bd25e3476de38e4ba0007a90d3a4806f58bb0",
        "# Institutional vs actor perception divergence"),
    row("programme/sources.md", 11262,
        "f2a2a37947e85c80c2fe1dd8f27c6dcf05e32ecf348cf94a4370fa98f59a26cb",
        "# Source custody and prior-art comparison"),
];

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(4).unwrap()
}

fn read(path: &Path) -> Vec<u8> {
    fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

#[derive(Debug, PartialEq, Eq)]
enum Fault {
    Length,
    Utf8,
    Heading,
    Hash,
}

fn validate(r: &Row, bytes: &[u8]) -> Result<(), Fault> {
    if bytes.len() != r.len {
        return Err(Fault::Length);
    }
    let text = str::from_utf8(bytes).map_err(|_| Fault::Utf8)?;
    // Column-one ATX H1. Ignore the line terminator, not spaces in the title.
    if text.lines().find(|line| line.starts_with("# ")) != Some(r.h1) {
        return Err(Fault::Heading);
    }
    if format!("{:x}", Sha256::digest(bytes)) != r.sha {
        return Err(Fault::Hash);
    }
    Ok(())
}

fn collect_md(dir: &Path, paths: &mut BTreeSet<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let entry = entry.unwrap();
        let p = entry.path();
        let kind = entry.file_type().unwrap();
        assert!(!kind.is_symlink(), "unexpected link: {}", p.display());
        if kind.is_dir() {
            collect_md(&p, paths);
        } else if p.extension() == Some(OsStr::new("md")) {
            assert!(kind.is_file(), "not a regular file: {}", p.display());
            assert!(paths.insert(p));
        }
    }
}

#[test]
fn exact_markdown_inventory() {
    let dir = root().join(DIR);
    let expected: BTreeSet<_> = ROWS.iter().map(|r| dir.join(r.rel)).collect();
    assert_eq!(expected.len(), ROWS.len(), "duplicate manifest path");
    let mut found = BTreeSet::new();
    collect_md(&dir, &mut found);
    assert_eq!(found, expected, "missing or extra Markdown file");
    for r in &ROWS {
        assert_eq!(validate(r, &read(&dir.join(r.rel))), Ok(()), "{}", r.rel);
    }
}

#[derive(Clone, Copy)]
enum Slot {
    Protocol,
    NativeList,
}

struct Archive {
    src: &'static str,
    slot: Slot,
    refs: &'static [&'static str],
}

const ARCHIVES: [Archive; 3] = [
    Archive {
        src: "experiments/002_cognitive_warfare_and_asi/code/cogops_rust/economics_benchmark/files.rs",
        slot: Slot::Protocol,
        refs: &[EP],
    },
    Archive {
        src: "experiments/002_cognitive_warfare_and_asi/code/cogops_rust/longitudinal/archive.rs",
        slot: Slot::NativeList,
        refs: &[LP, README],
    },
    Archive {
        src: "experiments/002_cognitive_warfare_and_asi/code/cogops_rust/ranking_campaign/archive.rs",
        slot: Slot::Protocol,
        refs: &[RP],
    },
];

fn quoted(rel: &str) -> String {
    format!("\"{DIR}/{rel}\"")
}

#[derive(Debug, PartialEq, Eq)]
enum RefFault {
    Declaration,
    Missing(&'static str),
    Extra(&'static str),
}

// A source-text check of the two declaration forms at this revision.
// It neither executes the archive nor treats snapshot paths as native paths.
fn check_refs(a: &Archive, src: &str) -> Result<(), RefFault> {
    let marker = match a.slot {
        Slot::Protocol => "const PROTOCOL: &str =",
        Slot::NativeList => "const NATIVE_SOURCES: &[&str] =",
    };
    let (_, tail) = src.split_once(marker).ok_or(RefFault::Declaration)?;
    let rhs = tail.split_once(';').ok_or(RefFault::Declaration)?.0.trim();
    for r in &ROWS {
        let lit = quoted(r.rel);
        let declared = match a.slot {
            Slot::Protocol => rhs == lit.as_str(),
            Slot::NativeList => {
                let list = rhs.strip_prefix("&[")
                    .and_then(|s| s.strip_suffix(']'))
                    .ok_or(RefFault::Declaration)?;
                list.split(',').any(|s| s.trim() == lit.as_str())
            }
        };
        if a.refs.contains(&r.rel) {
            if !declared {
                return Err(RefFault::Missing(r.rel));
            }
        } else if src.contains(lit.as_str()) {
            return Err(RefFault::Extra(r.rel));
        }
    }
    Ok(())
}

#[test]
fn archive_bindings() {
    let mut bound = BTreeSet::new();
    for a in &ARCHIVES {
        let src = fs::read_to_string(root().join(a.src)).unwrap();
        assert_eq!(check_refs(a, &src), Ok(()), "{}", a.src);
        for &rel in a.refs {
            assert!(ROWS.iter().any(|r| r.rel == rel));
            assert!(bound.insert(rel), "repeated binding: {rel}");
        }
    }
    assert_eq!(bound.len(), 4);
    assert_eq!(ROWS.len() - bound.len(), 8);
}

fn first_column<'a>(text: &'a str, header: &str) -> Vec<&'a str> {
    let mut lines = text.lines().skip_while(|line| !line.starts_with(header));
    lines.next().expect("missing table header");
    let rule = lines.next().expect("missing table separator");
    assert!(rule.starts_with('|') && rule.contains("---"));
    lines.take_while(|line| line.starts_with('|'))
        .map(|line| line.split('|').nth(1).unwrap().trim().trim_matches('`'))
        .collect()
}

#[test]
fn crosswalk_and_taxonomy_row_keys() {
    let dir = root().join(DIR);
    let cross = fs::read_to_string(dir.join("programme/crosswalk_19l57g1.md")).unwrap();
    assert_eq!(first_column(&cross, "| Term |"), vec![
        "carrier", "presentation", "actor", "institution", "presentation family",
        "fiber", "knowledge, information", "authorization",
    ]);
    let tax = fs::read_to_string(dir.join("programme/derivation_unit_taxonomy.md")).unwrap();
    assert_eq!(first_column(&tax, "| Class |"), vec![
        "derivation_candidate", "model_contract", "executable_evidence",
        "literature_scope", "archive_administration", "expository_context",
    ]);
}

#[test]
fn byte_negative_controls() {
    let r = &ROWS[0];
    let good = read(&root().join(DIR).join(r.rel));
    assert_eq!(validate(r, &good), Ok(()));

    let start = good.windows(r.h1.len()).position(|w| w == r.h1.as_bytes()).unwrap();
    let after = start + r.h1.len();
    let body_letter = after + good[after..].iter().position(u8::is_ascii_alphabetic).unwrap();

    let mut corrupt = good.clone();
    corrupt[body_letter] ^= 0x20; // Same length, valid text, unchanged H1.
    assert_eq!(validate(r, &corrupt), Err(Fault::Hash));

    assert_eq!(validate(r, &good[..good.len() - 1]), Err(Fault::Length));

    let mut wrong_h1 = good.clone();
    wrong_h1[start + 2] ^= 0x20; // Still an H1 of the same length.
    assert_eq!(validate(r, &wrong_h1), Err(Fault::Heading));
}

#[test]
fn missing_native_reference_controls() {
    for a in &ARCHIVES {
        let src = fs::read_to_string(root().join(a.src)).unwrap();
        assert_eq!(check_refs(a, &src), Ok(()));
        for &rel in a.refs {
            let basename = rel.rsplit('/').next().unwrap();
            let changed = src.replace(quoted(rel).as_str(), &format!("\"docs/{basename}\""));
            assert_ne!(changed, src);
            assert_eq!(check_refs(a, &changed), Err(RefFault::Missing(rel)), "{}", a.src);
        }
    }
}
