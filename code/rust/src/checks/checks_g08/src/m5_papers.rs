//! Author the 64 Milestone 5 derivation papers (Waves 3, 4, 5) in dag/derivations/06_wdp.
//!
//! The table of papers is `data/m5_papers.json` in this crate (one object per paper); the
//! fixed text is in `m5_template`. The generator writes one file per row and overwrites what
//! is there. It computes nothing about the mathematics: every paper gets the same prose with
//! its identifiers filled in. The oracle and test-tier paths written into each paper are the
//! ones the table and the template name; this module does not check that they exist.
//!
//! Each paper's UUID is the version-5 UUID of `omega_codex:tfq:<id>:<filename>` in the DNS
//! namespace, so regeneration is deterministic.

use crate::m5_template::{render, Fields};
use crate::pyjson::J;
use codex_check_common::repo_path;

pub const DERIVATIONS_DIR: &str = "dag/derivations/06_wdp";
const PAPERS_JSON: &str = include_str!("../data/m5_papers.json");

/// SHA-1 (FIPS 180-4), needed only for version-5 UUIDs.
pub fn sha1(data: &[u8]) -> [u8; 20] {
    let mut h: [u32; 5] = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in msg.chunks(64) {
        let mut w = [0u32; 80];
        for (i, word) in block.chunks(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let (mut a, mut b, mut c, mut d, mut e) = (h[0], h[1], h[2], h[3], h[4]);
        for (i, wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | (!b & d), 0x5A827999),
                20..=39 => (b ^ c ^ d, 0x6ED9EBA1),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDC),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let t = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(*wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 20];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

/// Version-5 UUID of `name` in the DNS namespace, in the usual hyphenated lower-case form.
pub fn uuid5_dns(name: &str) -> String {
    const NAMESPACE_DNS: [u8; 16] =
        [0x6b, 0xa7, 0xb8, 0x10, 0x9d, 0xad, 0x11, 0xd1, 0x80, 0xb4, 0x00, 0xc0, 0x4f, 0xd4, 0x30, 0xc8];
    let mut input = NAMESPACE_DNS.to_vec();
    input.extend_from_slice(name.as_bytes());
    let digest = sha1(&input);
    let mut b = [0u8; 16];
    b.copy_from_slice(&digest[..16]);
    b[6] = (b[6] & 0x0f) | 0x50;
    b[8] = (b[8] & 0x3f) | 0x80;
    let hex: String = b.iter().map(|x| format!("{x:02x}")).collect();
    format!("{}-{}-{}-{}-{}", &hex[0..8], &hex[8..12], &hex[12..16], &hex[16..20], &hex[20..32])
}

/// The table of papers, in order.
pub fn papers() -> Vec<J> {
    match J::parse(PAPERS_JSON).expect("data/m5_papers.json parses") {
        J::Arr(rows) => rows,
        _ => panic!("data/m5_papers.json is not a list"),
    }
}

fn strings(row: &J, key: &str) -> Vec<String> {
    row[key].as_arr().unwrap_or(&[]).iter().map(|v| v.as_str().unwrap_or("").to_string()).collect()
}

/// (file name, full text) of one paper.
pub fn render_paper(row: &J) -> (String, String) {
    let text = |key: &str| row[key].as_str().unwrap_or_else(|| panic!("paper row lacks {key}"));
    let (id_str, filename, lean_mod, oracle) = (text("id"), text("filename"), text("lean_module"), text("oracle"));
    let u = uuid5_dns(&format!("omega_codex:tfq:{id_str}:{filename}"));
    let thms = strings(row, "lean_theorems");
    let thms_yaml = thms.iter().map(|t| format!("  - \"{t}\"")).collect::<Vec<_>>().join("\n");
    let thms_md = thms.iter().map(|t| format!("- `{t}`")).collect::<Vec<_>>().join("\n");
    let ledger_yaml = strings(row, "ledger_rows").iter().map(|r| format!("  - \"{r}\"")).collect::<Vec<_>>().join("\n");
    let lean_rel_file = format!("{}.lean", lean_mod.replace('.', "/"));
    let (u_test, i_test, e_test, m_test) = if oracle.contains("/genesis_bridges/") {
        (
            "code/python/tests/unit/test_genesis_bridges_unit.py",
            "code/python/tests/integration/test_m5_genesis_bridges_pipeline.py",
            "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
            "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
        )
    } else if oracle.contains("/standalone_calculi/") {
        (
            "code/python/tests/unit/test_standalone_calculi_unit.py",
            "code/python/tests/integration/test_m5_standalone_calculi_pipeline.py",
            "code/python/tests/e2e/test_e2e_m5_genesis_to_wdp_boundary.py",
            "code/python/tests/mutation/test_adversarial_m5_genesis_and_router_mutations.py",
        )
    } else {
        (
            "code/python/tests/unit/test_quantum_supplements_unit.py",
            "code/python/tests/integration/test_m5_quantum_supplements_pipeline.py",
            "code/python/tests/e2e/test_e2e_m5_quantum_state_discrimination.py",
            "code/python/tests/mutation/test_adversarial_m5_float_firewall_mutations.py",
        )
    };
    let content = render(&Fields {
        child: text("child"),
        code: text("code"),
        e_test,
        i_test,
        id_str,
        lean_mod,
        lean_rel_file: &lean_rel_file,
        ledger_yaml: &ledger_yaml,
        m_test,
        oracle,
        parent: text("parent"),
        thms_md: &thms_md,
        thms_yaml: &thms_yaml,
        title: text("title"),
        u: &u,
        u_test,
    });
    // the frontmatter names the Rust port of the oracle and the Rust test files, as
    // checks_g05 migrate_papers_to_rust rewrites the papers on disk
    let root = codex_check_common::repo_root();
    let content = match codex_check_common::papers_port::migrate_paper(&root, &codex_check_common::papers_port::port_test_files(&root), &content) {
        Some((migrated, _)) => migrated,
        None => content,
    };
    (filename.to_string(), content)
}

/// Write every paper; returns the exit code.
pub fn main() -> i32 {
    let dir = repo_path(DERIVATIONS_DIR);
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("error: {}: {e}", dir.display());
        return 1;
    }
    let rows = papers();
    for row in &rows {
        let (filename, content) = render_paper(row);
        if let Err(e) = std::fs::write(dir.join(&filename), content) {
            eprintln!("error: {filename}: {e}");
            return 1;
        }
    }
    println!("Authored {} derivation papers in {}", rows.len(), dir.display());
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha1_and_uuid5_known_vectors() {
        let hex = |d: [u8; 20]| d.iter().map(|x| format!("{x:02x}")).collect::<String>();
        assert_eq!(hex(sha1(b"abc")), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(hex(sha1(b"")), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
        // uuid.uuid5(uuid.NAMESPACE_DNS, "python.org")
        assert_eq!(uuid5_dns("python.org"), "886313e1-3b8a-5372-9b90-0c9aee199e5d");
    }
}
