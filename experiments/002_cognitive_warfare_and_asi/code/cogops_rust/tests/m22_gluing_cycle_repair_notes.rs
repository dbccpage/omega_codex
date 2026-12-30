#![forbid(unsafe_code)]

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::str;

const BASE: &str = "dag/derivations/cw_migration";
const PREFIX: [&str; 3] = [
    "../../../lean4/",
    "../../../code/rust/src/",
    "../../../code/rust/tests/",
];

// None means OWE-8032, not "skip the existence check".
const LEAN: [(&str, Option<u32>); 9] = [
    ("WeightedProfileDefect.lean", None),
    ("OneClickGluing.lean", None),
    ("BinaryCycleFeasibility.lean", None),
    ("CochainExactness.lean", None),
    ("RationalChshGluing.lean", None),
    ("FiniteSupportGluing.lean", Some(10593)),
    ("CapBoundedElimination.lean", Some(10587)),
    ("ContextGraphBoundary.lean", Some(10578)),
    ("PairwiseGlobalObstruction.lean", Some(10577)),
];

const TEST: [(&str, usize); 11] = [
    ("archived_born_support.rs", 3),
    ("biased_cycle.rs", 4),
    ("binary_cycle_feasibility.rs", 8),
    ("cochain_exactness.rs", 9),
    ("constraint_triangle.rs", 2),
    ("context_graph_boundary.rs", 5),
    ("finite_support_gluing.rs", 9),
    ("odd_cycle_repair.rs", 5),
    ("one_click_gluing.rs", 7),
    ("probabilistic_gluing.rs", 32),
    ("rational_chsh_gluing.rs", 4),
];

// (Exact src suffix, index of the cited suite.)
const SRC: [(&str, usize); 17] = [
    ("archived_born_support.rs", 0),
    ("one_click_gluing.rs", 8),
    ("deficiency_lp/probabilistic_gluing/forest_repair.rs", 9),
    ("deficiency_lp/probabilistic_gluing/biased_cycle.rs", 1),
    ("binary_cycle_feasibility.rs", 2),
    ("deficiency_lp/probabilistic_gluing/elimination.rs", 9),
    ("cochain_exactness.rs", 3),
    ("deficiency_lp/probabilistic_gluing/common_separator.rs", 9),
    ("deficiency_lp/probabilistic_gluing/componentwise.rs", 9),
    ("context_graph_boundary.rs", 5),
    ("finite_support_gluing.rs", 6),
    ("deficiency_lp/probabilistic_gluing/separator_packing.rs", 9),
    ("odd_cycle_repair.rs", 7),
    ("constraint_triangle.rs", 4),
    ("deficiency_lp/probabilistic_gluing.rs", 9),
    ("deficiency_lp/probabilistic_gluing/running_intersection.rs", 9),
    ("rational_chsh_gluing.rs", 10),
];

struct Row {
    dir: &'static str,
    bytes: usize,
    sha: &'static str,
    l: usize,
    s: usize,
}
const fn row(dir: &'static str, bytes: usize, sha: &'static str, l: usize, s: usize) -> Row {
    Row { dir, bytes, sha, l, s }
}
const ROWS: [Row; 28] = [
    row("archived_born_support", 3904, "3cf1c3afadd43340cc61710790bfdac68a1b70ccb3823233aa40ac7584819900", 1, 0),
    row("archived_ray_parity", 3078, "a6be7eb98cea293d9a345e50427f0bbde375569c85a22398d12b323b0a2d4676", 1, 1),
    row("bag_decomposed_probabilistic_repair", 3066, "bd96559661a6a57a951ea439d6e09a1f1c2ae2ad21af2ff16b21e2e420b05c05", 0, 2),
    row("biased_cycle_feasibility", 3805, "cdccc374316cf03bacb353587b9a29d8f8eac5cca1376fd836c7374c3817c352", 0, 3),
    row("biased_cycle_parity_reduction", 3314, "d3a4cf813352ee8f0e5c65e75c900ca6a813dc29e447084f6e2a91f03a5be1ab", 0, 3),
    row("binary_cycle_feasibility", 3744, "25ce0138e6cbe1d2b2dc41cccb615bde73a641b6ff4d5cbd1d1d9c662843b811", 2, 4),
    row("cap_bounded_elimination", 2206, "f6c5a25b6ef254986c5d10ccb8ca1822e31894f36da8ee905a81cb978a63d2eb", 6, 5),
    row("cochain_exactness", 3042, "5b4644ef5175f47108f26bd0ba29b5205b8f038e18193eb8ef3ef892ef29b729", 3, 6),
    row("cochain_rewiring", 2929, "7f27161a3ea3af2be575e68f4979ff49195cbab267caa7bd95dd77b910ac2840", 3, 6),
    row("common_separator_probabilistic_repair", 3459, "3d9f0ecf4b98e9b34ba929b5d887c0bca47f447103f4d49c19410ccb4b8f61f3", 0, 7),
    row("complete_cycle_repair", 3665, "59f1dfd88e244022215638ccba233f81499eb4133e22a1fe6cb32984bfe452f2", 2, 4),
    row("componentwise_probabilistic_repair", 3209, "78e0ff1aef6e28283eb660eb0f8ed5a396e162e09178225f802a98d9bf372757", 0, 8),
    row("context_graph_boundary", 4822, "37692d890f125ea0e75949d91a69c117556e24eaa8be46fe0945236cfc168548", 7, 9),
    row("cycle_contextual_fraction", 3532, "580c32689f5d109f8eb4cb21aa7a0ff3af2cf0ca0eaf04e22099c5935fcaac37", 2, 4),
    row("delayed_cochain_defect", 2825, "4c74eb946f95596b1426dfd14b0d84129f5dbca07fe90b6f0ce56b8d6a8cdfb8", 3, 6),
    row("elimination_bags_probabilistic_repair", 3244, "48a6ed6599cc8f470c28338191a766057b6b764e1fbf434e9c0caaf72a7fa3ea", 0, 5),
    row("fill_free_elimination", 1613, "c7acfab62d79444db72463faff7f92420e3397beb8e05ce9bf7bf66185365705", 0, 5),
    row("finite_support_gluing", 4331, "84c36ec8e000307299a890633749b671bf0b4d1235a9d79c5c9ccb3188e1edcc", 5, 10),
    row("fractional_separator_packing", 3245, "076658a2a2bc5ceb5e2840fc986895e979a3f87d743985b8fb90b9be4133bb26", 0, 11),
    row("odd_cycle_repair", 3775, "7de91c3341d26b05c2f02e95a6d943c8c9f562b890bb37c8ab4617a731d67fe2", 4, 12),
    row("one_click_matching", 4141, "ff30bfd449212aa1f95b28b5e55249598b50649f2263e12239684a9200bcf390", 1, 1),
    row("pairwise_global_obstruction", 1576, "abc2ff481334c5b244db85dbdb2d6355ce5b1e4a39e90dab031cdbddb88fbfda", 8, 13),
    row("probabilistic_gluing", 4168, "ba9b9eb98c91840ab6c8b49b3e3027011089814c45eeaf81cad6c13625dbebde", 0, 14),
    row("probabilistic_running_intersection", 3740, "65d64cac694183e732017d94cd6d5e96b2af60dd58e03d0c8d04779072321712", 0, 15),
    row("rational_chsh_gluing", 4864, "3078afd03fffd9e8f9e3c8120f34c4bbfab8278ff3dcf6aa3bccd6884b8b8e53", 4, 16),
    row("running_intersection_gluing", 3265, "4fb561bf75766d1159138de9b2a0b79dee5e5b5cee8b001e0438db1bc5556e21", 5, 10),
    row("running_intersection_local_repair", 3619, "30626b1d2799ce50cfad08db8025245f9ae439067ad018a0c22ff2fa445a172b", 0, 2),
    row("two_context_probabilistic_repair", 3092, "c0dcb791260ce8d72a8e13c437ed4b1caa8c09aab5caf3f4b2469a6bf50e291e", 0, 15),
];

fn krate() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}
fn repo() -> &'static Path {
    krate().ancestors().nth(3).unwrap()
}
fn directory(r: &Row) -> PathBuf {
    repo().join(BASE).join("source").join(r.dir)
}
fn targets(r: &Row) -> [&'static str; 3] {
    [LEAN[r.l].0, SRC[r.s].0, TEST[SRC[r.s].1].0]
}

#[derive(Debug, PartialEq, Eq)]
enum Fault { Length, Encoding, Heading, Links, Fence, Digest }

// Reader for the archive's ATX headings and plain inline destinations. This
// is intentionally not a general Markdown renderer. Repeated identical
// destinations denote the same target; their multiplicity is byte-pinned.
fn without_digest<'a>(r: &Row, raw: &'a [u8]) -> Result<[&'a str; 3], Fault> {
    if raw.len() != r.bytes { return Err(Fault::Length); }
    let text = str::from_utf8(raw).map_err(|_| Fault::Encoding)?;
    let want = targets(r);
    let mut got = [None; 3];
    let mut h1 = false;
    let mut fence: Option<(u8, usize)> = None;

    for line in text.trim_start_matches('\u{feff}').lines().map(str::trim) {
        let b = line.as_bytes();
        if let Some(&ch) = b.first() {
            if ch == b'~' || ch == b'`' {
                let k = b.iter().take_while(|&&v| v == ch).count();
                if k >= 3 {
                    match fence {
                        None => fence = Some((ch, k)),
                        Some((fc, n)) if fc == ch && k >= n && line[k..].trim().is_empty() =>
                            fence = None,
                        _ => {}
                    }
                    continue;
                }
            }
        }
        if fence.is_some() { continue; }

        let k = b.iter().take_while(|&&x| x == b'#').count();
        if (1..=6).contains(&k) &&
            (k == b.len() || b[k] == b' ' || b[k] == b'\t') {
            if line[k..].trim().trim_end_matches('#').trim().is_empty() {
                return Err(Fault::Heading);
            }
            h1 |= k == 1;
        }

        let mut rest = line;
        while let Some((label_part, after)) = rest.split_once("](") {
            let (dest, next) = after.split_once(')').ok_or(Fault::Links)?;
            rest = next;
            if !label_part.contains('[') { continue; }
            let mut in_family = false;
            for i in 0..3 {
                if let Some(suffix) = dest.strip_prefix(PREFIX[i]) {
                    if suffix != want[i] { return Err(Fault::Links); }
                    got[i] = Some(suffix);
                    in_family = true;
                    break;
                }
            }
            let file = dest.split(['#', '?']).next().unwrap_or(dest);
            if !in_family
                && !dest.starts_with("../../../atlas/papers/")
                && (file.ends_with(".rs") || file.ends_with(".lean"))
            {
                return Err(Fault::Links);
            }
        }
    }
    if fence.is_some() { return Err(Fault::Fence); }
    if !h1 { return Err(Fault::Heading); }
    match got {
        [Some(l), Some(s), Some(t)] => Ok([l, s, t]),
        _ => Err(Fault::Links),
    }
}

fn pinned<'a>(r: &Row, raw: &'a [u8]) -> Result<[&'a str; 3], Fault> {
    let links = without_digest(r, raw)?;
    if format!("{:x}", Sha256::digest(raw)) != r.sha { return Err(Fault::Digest); }
    Ok(links)
}

fn regular(p: &Path) {
    let m = fs::symlink_metadata(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    assert!(m.file_type().is_file(), "not a regular file: {}", p.display());
}
fn note_bytes(r: &Row) -> Vec<u8> {
    let d = directory(r);
    assert!(fs::symlink_metadata(&d).unwrap().file_type().is_dir(), "{}", d.display());
    let mut entries = fs::read_dir(&d).unwrap();
    let entry = entries.next().expect("empty note directory").unwrap();
    assert_eq!(entry.file_name().as_os_str(), OsStr::new("README.md"), "{}", r.dir);
    assert!(entries.next().is_none(), "extra entry in {}", d.display());
    let p = entry.path();
    regular(&p);
    fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[test]
fn reads_registered_notes_and_checks_migrated_targets() {
    let dirs: Vec<_> = ROWS.iter().map(|r| r.dir).collect();
    assert_eq!(dirs.iter().copied().collect::<BTreeSet<_>>().len(), 28);

    // source/ also contains other milestones. Compare to the M22 row rather
    // than imposing a count on the whole source/ directory.
    let reg = fs::read_to_string(repo().join(BASE).join("der_10568_bulk_registration.md")).unwrap();
    let mut lines = reg.lines().filter_map(|s| s.strip_prefix("- DER-10573 (M22): "));
    let list = lines.next().unwrap().trim_end().strip_suffix('.').unwrap();
    assert!(lines.next().is_none());
    assert_eq!(list.split(", ").collect::<Vec<_>>(), dirs);

    let mut lc = BTreeMap::<String, usize>::new();
    let mut sc = BTreeMap::<String, usize>::new();
    let mut tc = BTreeMap::<String, usize>::new();
    let mut ported_notes = 0;
    let mut owed_notes = 0;
    for r in &ROWS {
        let raw = note_bytes(r);
        let [l, s, t] = pinned(r, &raw).unwrap_or_else(|e| panic!("{}: {e:?}", r.dir));
        let lp = repo().join("lean4/CognitiveWarfare/Source").join(l);
        let ported = LEAN[r.l].1.is_some();
        assert_eq!(lp.try_exists().unwrap(), ported, "{}", lp.display());
        if ported {
            regular(&lp);
            ported_notes += 1;
        } else {
            // Distinguish absence from permission errors and dangling links.
            assert_eq!(fs::symlink_metadata(&lp).unwrap_err().kind(), ErrorKind::NotFound);
            owed_notes += 1;
        }
        regular(&krate().join(".").join(s));
        regular(&krate().join("tests").join(t));
        *lc.entry(l.to_owned()).or_default() += 1;
        *sc.entry(s.to_owned()).or_default() += 1;
        *tc.entry(t.to_owned()).or_default() += 1;
    }
    assert_eq!((lc.len(), sc.len(), tc.len()), (9, 17, 11));
    assert_eq!(LEAN.iter().filter(|v| v.1.is_some()).count(), 4);
    assert_eq!(LEAN.iter().filter(|v| v.1.is_none()).count(), 5);
    assert_eq!((ported_notes, owed_notes), (5, 23));
    assert_eq!(LEAN.map(|(k, _)| lc[k]), [12,3,3,3,2,2,1,1,1]);
    assert_eq!(SRC.map(|(k, _)| sc[k]), [1,2,2,2,3,3,3,1,1,1,2,1,1,1,1,2,1]);
    assert_eq!(TEST.map(|(k, _)| tc[k]), [1,2,3,3,1,1,2,1,2,11,1]);
}

#[test]
fn historical_count_is_per_suite_not_per_note() {
    // Read the dated statement, scoped to this node. Counting present-day
    // #[test] strings would neither identify that run nor establish a pass.
    let book = fs::read_to_string(repo().join("atlas/000-ATLAS-DAG/atlas_claim_ledger.md")).unwrap();
    let block = book.split_once("<a id=\"der-10573\"></a>").unwrap().1
        .split("<a id=\"").next().unwrap();
    let list = block.split_once("The crate tests ").unwrap().1
        .split_once(" passed on 2026-11-17").unwrap().0;
    let observed: Vec<(&str, usize)> = list.split("code/rust/src/cognitive_warfare/tests/")
        .skip(1).map(|s| {
            let (file, tail) = s.split_once(" (").unwrap();
            let (n, _) = tail.split_once(" tests)").unwrap();
            (file, n.parse().unwrap())
        }).collect();
    assert_eq!(observed.as_slice(), &TEST[..]);
    assert_eq!(observed.iter().map(|v| v.1).sum::<usize>(), 88);
}

#[test]
fn independent_negative_controls() {
    let r = &ROWS[1]; // archived_ray_parity
    let raw = note_bytes(r);
    assert!(pinned(r, &raw).is_ok());

    assert_eq!(without_digest(r, &raw[..raw.len()-1]), Err(Fault::Length));
    let mut corrupt = raw.clone();
    corrupt[0] = 0xff;
    assert_eq!(without_digest(r, &corrupt), Err(Fault::Encoding));

    let heading = raw.windows(b"# Parity".len()).position(|w| w == b"# Parity").unwrap();
    let mut no_heading = raw.clone();
    no_heading[heading] = b' ';
    assert_eq!(without_digest(r, &no_heading), Err(Fault::Heading));

    // Same size, valid heading and identical links: only the byte pin rejects it.
    let mut body_edit = raw.clone();
    body_edit[heading + 2] = b'R';
    assert!(without_digest(r, &body_edit).is_ok());
    assert_eq!(pinned(r, &body_edit), Err(Fault::Digest));

    // Same size, same prefix, same extension, wrong filename. Exercise all
    // three link slots with the digest comparison completely out of the path.
    let text = str::from_utf8(&raw).unwrap();
    for (pre, rel) in PREFIX.iter().zip(targets(r)) {
        let good = format!("{pre}{rel}");
        let (parent, file) = good.rsplit_once('/').unwrap();
        let bad = format!("{parent}/Z{}", &file[1..]);
        let changed = text.replace(good.as_str(), bad.as_str());
        assert_ne!(changed.as_str(), text);
        assert_eq!(changed.len(), raw.len());
        assert_eq!(without_digest(r, changed.as_bytes()), Err(Fault::Links));
    }
}
