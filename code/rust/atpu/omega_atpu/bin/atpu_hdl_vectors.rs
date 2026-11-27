//! Reference vectors for the FPGA rank-certificate checker in `hdl/`.
//!
//! Every case is a word frame (the format the hardware reads) plus the verdict
//! the hardware must give. The verdict comes from this crate's own host checker,
//! [`check_rank_certificate_for`], mapped to a one-byte code, then passed
//! through [`hardware_envelope`], which states the hardware's smaller declared
//! limits. Nothing here re-implements the check: the Rust checker is the oracle.
//!
//! Usage:
//!   atpu_hdl_vectors --out DIR     write frames.hex, expected.hex, demo.hex,
//!                                  counts.vh and manifest.json into DIR
//!   atpu_hdl_vectors --check DIR   regenerate in memory and compare bytes;
//!                                  exit 1 on any difference
//!
//! Frame format (32-bit words): MAGIC, requested_p, cert_p, rows, cols,
//! rows*cols signed entries of A (row-major, i32), cert_rows, cert_cols, rank,
//! npiv, pivots.., nleft, (len, entries..)*, nkernel, (len, entries..)*.
//! In `frames.hex` each line is 9 hex digits: bit 32 marks the frame's last word.
//! In `expected.hex` each line is 10 hex digits: code (8 bits), a (16), b (16).

use omega_atpu::error::{AtpuError, CertificateRejection, RefusalReason};
use omega_atpu::fixtures::{rp2_six_vertex, sphere_s2, torus_3x3, Lcg};
use omega_atpu::modp::{check_rank_certificate_for, CpuEngine, ModPRankCertificate, RankEngine};
use omega_atpu::{AtpuBudget, IntMatrix, SimplicialComplex};
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::path::Path;

const MAGIC: u32 = 0xA7B0_0001;

/// The hardware's declared capacity. Outside it the device answers
/// `BUDGET_HW_LIMIT` (no evidence), never a guess.
const HW_MAX_DIM: usize = 16;
const HW_MODULUS_BOUND: u32 = 1 << 16;
/// Longest frame an in-envelope certificate can need: 5 header words,
/// 16 * 16 entries of A, 3 shape words, 1 + 16 pivots, and two vector lists
/// of 1 + 16 * (1 + 16) words. A longer frame is a budget stop, so the device
/// never waits on an unbounded count (`npiv`, `nleft`, `nker`, `len` are
/// untrusted 32-bit fields). Every longer frame inside the m, n <= 16 limit
/// is one the Rust checker rejects on shape, so no accept is lost.
const HW_MAX_FRAME_WORDS: usize = 5 + 16 * 16 + 3 + (1 + 16) + 2 * (1 + 16 * (1 + 16));

mod code {
    pub const ACCEPT: u8 = 0x01;
    pub const MODULUS_MISMATCH: u8 = 0x10;
    pub const MODULUS_TOO_LARGE: u8 = 0x11;
    pub const NOT_PRIME: u8 = 0x12;
    pub const SHAPE_MATRIX: u8 = 0x20;
    pub const SHAPE_RANK: u8 = 0x21;
    pub const PIVOTS_NOT_INCREASING: u8 = 0x22;
    pub const SHAPE_VECTORS: u8 = 0x23;
    pub const ENTRY_NOT_REDUCED: u8 = 0x24;
    pub const LEFT_INVERSE_FAILS: u8 = 0x25;
    pub const KERNEL_NOT_NORMALISED: u8 = 0x26;
    pub const KERNEL_NOT_IN_KERNEL: u8 = 0x27;
    pub const BUDGET_HW_LIMIT: u8 = 0x30;
    pub const MALFORMED_FRAME: u8 = 0x31;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Verdict {
    code: u8,
    a: u16,
    b: u16,
}

impl Verdict {
    fn new(code: u8, a: usize, b: usize) -> Self {
        let narrow =
            |x: usize| u16::try_from(x).expect("index fits 16 bits inside the hw envelope");
        Self {
            code,
            a: narrow(a),
            b: narrow(b),
        }
    }
}

/// Map the Rust checker's answer to the hardware code. Panics on an outcome
/// the hardware has no code for: that would be a generator bug, not a vector.
fn rust_verdict(result: &Result<usize, AtpuError>) -> Verdict {
    use CertificateRejection as C;
    match result {
        Ok(r) => Verdict::new(code::ACCEPT, *r, 0),
        Err(AtpuError::Refused(RefusalReason::ModulusTooLarge { .. })) => {
            Verdict::new(code::MODULUS_TOO_LARGE, 0, 0)
        }
        Err(AtpuError::Refused(RefusalReason::NotPrime { .. })) => {
            Verdict::new(code::NOT_PRIME, 0, 0)
        }
        Err(AtpuError::CertificateRejected { rejection, .. }) => match rejection {
            C::ModulusMismatch { .. } => Verdict::new(code::MODULUS_MISMATCH, 0, 0),
            C::ShapeMismatch { what } => match what.as_str() {
                "matrix" => Verdict::new(code::SHAPE_MATRIX, 0, 0),
                "rank" => Verdict::new(code::SHAPE_RANK, 0, 0),
                "vectors" => Verdict::new(code::SHAPE_VECTORS, 0, 0),
                other => panic!("unmapped shape rejection {other}"),
            },
            C::PivotColumnsNotIncreasing => Verdict::new(code::PIVOTS_NOT_INCREASING, 0, 0),
            C::EntryNotReduced { .. } => Verdict::new(code::ENTRY_NOT_REDUCED, 0, 0),
            C::LeftInverseFails { i, j } => Verdict::new(code::LEFT_INVERSE_FAILS, *i, *j),
            C::KernelNotNormalised { vector } => {
                Verdict::new(code::KERNEL_NOT_NORMALISED, *vector, 0)
            }
            C::KernelVectorNotInKernel { vector, row } => {
                Verdict::new(code::KERNEL_NOT_IN_KERNEL, *vector, *row)
            }
            other => panic!("unmapped rejection {other:?}"),
        },
        Err(other) => panic!("unmapped outcome {other:?}"),
    }
}

/// The hardware checks in the Rust order, but it reads the modulus before the
/// matrix and has smaller limits. So: the modulus binding and the 2^31 bound
/// agree with Rust; then a modulus at or above 2^16 is a hardware budget stop;
/// then primality agrees with Rust; then a matrix side above 16 is a budget
/// stop; then a frame longer than [`HW_MAX_FRAME_WORDS`] is a budget stop;
/// everything after that agrees with Rust verdict for verdict.
fn hardware_envelope(
    a: &IntMatrix,
    requested: u32,
    cert_p: u32,
    frame_words: usize,
    rust: Verdict,
) -> Verdict {
    if requested != cert_p || cert_p >= 1 << 31 {
        return rust;
    }
    if cert_p >= HW_MODULUS_BOUND {
        return Verdict::new(code::BUDGET_HW_LIMIT, 0, 0);
    }
    if rust.code == code::NOT_PRIME {
        return rust;
    }
    if a.rows > HW_MAX_DIM || a.cols > HW_MAX_DIM || frame_words > HW_MAX_FRAME_WORDS {
        return Verdict::new(code::BUDGET_HW_LIMIT, 0, 0);
    }
    rust
}

fn w32(x: usize) -> u32 {
    u32::try_from(x).expect("frame field fits 32 bits")
}

/// Serialise faithfully, including inconsistent lengths, so shape defects
/// reach the hardware exactly as they reach the Rust checker.
fn frame(a: &IntMatrix, requested: u32, cert: &ModPRankCertificate) -> Vec<u32> {
    let mut f = vec![MAGIC, requested, cert.p, w32(a.rows), w32(a.cols)];
    for &x in &a.data {
        let x = i32::try_from(x).expect("matrix entry fits i32");
        f.push(x as u32);
    }
    f.extend([w32(cert.rows), w32(cert.cols), w32(cert.rank)]);
    f.push(w32(cert.pivot_cols.len()));
    f.extend(cert.pivot_cols.iter().map(|&c| w32(c)));
    for vecs in [&cert.left, &cert.kernel] {
        f.push(w32(vecs.len()));
        for v in vecs.iter() {
            f.push(w32(v.len()));
            f.extend(v.iter().copied());
        }
    }
    f
}

struct Case {
    name: String,
    words: Vec<u32>,
    rust: Option<Verdict>,
    hw: Verdict,
}

struct Gen {
    cases: Vec<Case>,
}

impl Gen {
    fn push(&mut self, name: String, a: &IntMatrix, requested: u32, cert: &ModPRankCertificate) {
        let rust = rust_verdict(&check_rank_certificate_for(a, requested, cert));
        let words = frame(a, requested, cert);
        let hw = hardware_envelope(a, requested, cert.p, words.len(), rust);
        self.cases.push(Case {
            name,
            words,
            rust: Some(rust),
            hw,
        });
    }

    /// A valid certificate, then a family of tampered ones. The verdict for
    /// each tampered case is whatever the Rust checker says: some tampering
    /// leaves a certificate valid, and the hardware must accept those too.
    fn family(&mut self, tag: &str, a: &IntMatrix, p: u32, rng: &mut Lcg) {
        let budget = AtpuBudget::default();
        let cert = CpuEngine
            .rank_certificate(a, p, &budget)
            .expect("reference engine certifies the base case");
        let r = cert.rank;
        self.push(format!("{tag}/valid"), a, p, &cert);
        if a.rows > HW_MAX_DIM || a.cols > HW_MAX_DIM || p >= HW_MODULUS_BOUND {
            return;
        }
        self.push(format!("{tag}/modulus_mismatch"), a, p ^ 1, &cert);

        let mut c = cert.clone();
        c.rows += 1;
        self.push(format!("{tag}/cert_rows_wrong"), a, p, &c);

        let mut c = cert.clone();
        c.rank += 1;
        self.push(format!("{tag}/rank_overclaimed"), a, p, &c);

        if r >= 2 {
            let mut c = cert.clone();
            c.pivot_cols.swap(0, 1);
            self.push(format!("{tag}/pivots_swapped"), a, p, &c);
        }
        if r >= 1 {
            let mut c = cert.clone();
            *c.pivot_cols.last_mut().unwrap() = a.cols;
            self.push(format!("{tag}/pivot_past_end"), a, p, &c);
        }
        if r >= 1 && a.rows >= 1 {
            let mut c = cert.clone();
            c.left[0].pop();
            self.push(format!("{tag}/left_truncated"), a, p, &c);

            let mut c = cert.clone();
            c.left[0][0] = p;
            self.push(format!("{tag}/left_entry_unreduced"), a, p, &c);

            let mut c = cert.clone();
            let k = (rng.next_u64() as usize) % a.rows;
            c.left[r - 1][k] = (c.left[r - 1][k] + 1) % p;
            self.push(format!("{tag}/left_bumped_k{k}"), a, p, &c);
        }
        if !cert.kernel.is_empty() {
            let free = (0..a.cols)
                .find(|c| !cert.pivot_cols.contains(c))
                .expect("a kernel vector implies a free column");
            let mut c = cert.clone();
            c.kernel[0][free] = 0;
            self.push(format!("{tag}/kernel_unnormalised"), a, p, &c);

            let mut c = cert.clone();
            c.kernel[0].push(0);
            self.push(format!("{tag}/kernel_too_long"), a, p, &c);

            if r >= 1 {
                let mut c = cert.clone();
                let t = c.kernel.len() - 1;
                let pc = c.pivot_cols[0];
                c.kernel[t][pc] = (c.kernel[t][pc] + 1) % p;
                self.push(format!("{tag}/kernel_bumped"), a, p, &c);
            }
        }
        // Random single-entry corruption, value kept below p.
        for s in 0..3 {
            let mut c = cert.clone();
            let left_ok = !c.left.is_empty() && a.rows > 0;
            let kernel_ok = !c.kernel.is_empty() && a.cols > 0;
            let use_left = match (left_ok, kernel_ok) {
                (false, false) => break,
                (true, false) => true,
                (false, true) => false,
                (true, true) => rng.next_u64().is_multiple_of(2),
            };
            let target = if use_left { &mut c.left } else { &mut c.kernel };
            let v = (rng.next_u64() as usize) % target.len();
            let e = (rng.next_u64() as usize) % target[v].len();
            target[v][e] = (rng.next_u64() % u64::from(p)) as u32;
            self.push(format!("{tag}/random_entry_{s}"), a, p, &c);
        }
        // Another matrix's certificate presented for this one.
        if a.rows >= 1 && a.cols >= 1 {
            let mut other = a.clone();
            let idx = (rng.next_u64() as usize) % other.data.len();
            other.data[idx] += 1;
            let oc = CpuEngine
                .rank_certificate(&other, p, &budget)
                .expect("reference engine certifies the neighbour");
            self.push(format!("{tag}/neighbour_certificate"), a, p, &oc);
        }
    }

    fn transport(&mut self, name: &str, words: Vec<u32>) {
        let hw = Verdict::new(code::MALFORMED_FRAME, 0, 0);
        self.cases.push(Case {
            name: name.into(),
            words,
            rust: None,
            hw,
        });
    }
}

fn boundary(facets: &[Vec<u32>], k: usize) -> IntMatrix {
    SimplicialComplex::from_facets(facets, usize::MAX)
        .expect("fixture complex")
        .boundary(k)
        .expect("fixture degree")
}

fn random_matrix(rng: &mut Lcg, rows: usize, cols: usize, spread: i64) -> IntMatrix {
    let data = (0..rows * cols)
        .map(|_| {
            let roll = rng.next_u64();
            if roll.is_multiple_of(3) {
                0
            } else {
                (roll / 3 % (2 * spread as u64 + 1)) as i64 - spread
            }
        })
        .collect();
    IntMatrix::new(rows, cols, data).expect("shape")
}

fn generate() -> Gen {
    let mut g = Gen { cases: Vec::new() };
    let mut rng = Lcg(0x0A7B_0001);

    for (name, facets) in [("sphere", sphere_s2()), ("rp2", rp2_six_vertex())] {
        for k in 1..=2 {
            for p in [2u32, 3, 5, 65521] {
                let a = boundary(&facets, k);
                g.family(&format!("{name}_d{k}_p{p}"), &a, p, &mut rng);
            }
        }
    }
    // Over the hardware limit: the torus's d1 is 9 x 27.
    g.family("torus_d1_p2", &boundary(&torus_3x3(), 1), 2, &mut rng);

    let primes = [2u32, 3, 7, 251, 40009, 65521];
    for s in 0..48usize {
        let rows = (rng.next_u64() % 17) as usize;
        let cols = (rng.next_u64() % 17) as usize;
        let spread = if s % 4 == 3 { 100_000 } else { 3 };
        let p = primes[s % primes.len()];
        let a = random_matrix(&mut rng, rows, cols, spread);
        g.family(&format!("rand{s:02}_{rows}x{cols}_p{p}"), &a, p, &mut rng);
    }
    // Rank-deficient on purpose: a duplicated row.
    let mut a = random_matrix(&mut rng, 8, 10, 2);
    for c in 0..10 {
        let v = a.get(0, c);
        a.set(7, c, v);
    }
    g.family("dup_row_8x10_p7", &a, 7, &mut rng);
    g.family(
        "too_tall_17x4_p3",
        &random_matrix(&mut rng, 17, 4, 2),
        3,
        &mut rng,
    );

    // Moduli: refused, not prime, or outside the hardware.
    let a = boundary(&sphere_s2(), 1);
    let base = CpuEngine
        .rank_certificate(&a, 3, &AtpuBudget::default())
        .expect("sphere d1 mod 3");
    for p in [
        0u32,
        1,
        4,
        9,
        65535,
        65537,
        2_147_483_647,
        0x8000_0000,
        u32::MAX,
    ] {
        let mut c = base.clone();
        c.p = p;
        g.push(format!("modulus_{p}"), &a, p, &c);
    }
    let big = CpuEngine
        .rank_certificate(&a, 65537, &AtpuBudget::default())
        .expect("sphere d1 mod 65537");
    g.push("sphere_d1_p65537/valid_outside_hw".into(), &a, 65537, &big);

    // Extremes of the envelope: i32::MIN and i32::MAX entries, 16 x 16, the
    // largest prime below 2^16, and degenerate shapes.
    let mut a = random_matrix(&mut rng, 16, 16, 3);
    for (i, x) in a.data.iter_mut().enumerate() {
        match i % 7 {
            0 => *x = i64::from(i32::MIN),
            3 => *x = i64::from(i32::MAX),
            5 => *x = i64::from(i32::MIN) + 1,
            _ => {}
        }
    }
    for p in [2u32, 3, 65521] {
        g.family(&format!("extremes_16x16_p{p}"), &a, p, &mut rng);
    }
    let mut a = random_matrix(&mut rng, 16, 16, 100_000);
    for i in 0..16 {
        for j in 0..i {
            a.set(i, j, 0);
        }
        a.set(i, i, 1);
    }
    g.family("full_rank_16x16_p65521", &a, 65521, &mut rng);
    for (r, c) in [(1usize, 16usize), (16, 1), (0, 16), (16, 0)] {
        g.family(
            &format!("edge_{r}x{c}_p65521"),
            &random_matrix(&mut rng, r, c, 1000),
            65521,
            &mut rng,
        );
    }
    let zero = IntMatrix::zeros(16, 16);
    g.family("zero_16x16_p3", &zero, 3, &mut rng);
    // Oversized: four copies of the kernel list. Rust rejects on shape; the
    // frame is longer than any in-envelope certificate, so the hardware stops.
    let mut c = CpuEngine
        .rank_certificate(&zero, 3, &AtpuBudget::default())
        .expect("zero matrix mod 3");
    let k = c.kernel.clone();
    for _ in 0..3 {
        c.kernel.extend(k.iter().cloned());
    }
    g.push(
        "zero_16x16_p3/kernel_list_x4_oversized".into(),
        &zero,
        3,
        &c,
    );

    // Transport defects. The Rust checker never sees these; the hardware must
    // not answer anything but MALFORMED_FRAME.
    let good = g.cases[0].words.clone();
    let mut t = good.clone();
    t.pop();
    g.transport("transport/truncated", t);
    let mut t = good.clone();
    t.push(0);
    g.transport("transport/trailing_word", t);
    let mut t = good.clone();
    t[0] ^= 1;
    g.transport("transport/bad_magic", t);
    // A length field of 2^32 - 1 in a short frame: s_last arrives long before
    // the count is consumed.
    let (rows, cols) = (good[3] as usize, good[4] as usize);
    let npiv_at = 5 + rows * cols + 3;
    let npiv = good[npiv_at] as usize;
    let mut t = good;
    t[npiv_at + 1 + npiv + 1] = u32::MAX; // first left vector's length
    g.transport("transport/huge_length_short_frame", t);
    g
}

fn hex_frames(cases: &[&Case]) -> String {
    let mut s = String::new();
    for c in cases {
        for (i, &w) in c.words.iter().enumerate() {
            let last = u64::from(i + 1 == c.words.len()) << 32;
            writeln!(s, "{:09x}", last | u64::from(w)).unwrap();
        }
    }
    s
}

fn hex_verdicts(cases: &[&Case]) -> String {
    let mut s = String::new();
    for c in cases {
        writeln!(s, "{:02x}{:04x}{:04x}", c.hw.code, c.hw.a, c.hw.b).unwrap();
    }
    s
}

fn sha(s: &str) -> String {
    hex::encode(Sha256::digest(s.as_bytes()))
}

fn render() -> Vec<(&'static str, String)> {
    let g = generate();
    let all: Vec<&Case> = g.cases.iter().collect();
    let frames = hex_frames(&all);
    let expected = hex_verdicts(&all);

    // Four frames for the breadboard demo ROM, chosen by name.
    let pick = [
        "rp2_d2_p3/valid",
        "rp2_d2_p2/valid",
        "rp2_d2_p2/kernel_bumped",
        "sphere_d1_p65537/valid_outside_hw",
    ];
    let demo: Vec<&Case> = pick
        .iter()
        .map(|n| {
            g.cases
                .iter()
                .find(|c| c.name == *n)
                .expect("demo case exists")
        })
        .collect();
    let demo_frames = hex_frames(&demo);
    let demo_expected = hex_verdicts(&demo);

    let nwords: usize = all.iter().map(|c| c.words.len()).sum();
    let demo_words: usize = demo.iter().map(|c| c.words.len()).sum();
    let counts = format!(
        "// Generated by atpu_hdl_vectors. Do not edit.\n\
         localparam integer NFRAMES = {};\n\
         localparam integer NWORDS = {};\n\
         localparam integer DEMO_NFRAMES = {};\n\
         localparam integer DEMO_NWORDS = {};\n\
         localparam integer MAX_FRAME_WORDS = {};\n\
         // A frame whose primality test (p = 65521) stalls the checker long\n\
         // enough to overflow the UART FIFO at simulation baud rates.\n\
         localparam integer IDX_SLOW_PRIME = {};\n",
        all.len(),
        nwords,
        demo.len(),
        demo_words,
        HW_MAX_FRAME_WORDS,
        g.cases
            .iter()
            .position(|c| c.name == "sphere_d2_p65521/valid")
            .expect("slow-prime case exists"),
    );

    let mut by_code = std::collections::BTreeMap::<String, usize>::new();
    for c in &all {
        *by_code.entry(format!("0x{:02x}", c.hw.code)).or_default() += 1;
    }
    let disagree = all
        .iter()
        .filter(|c| c.rust.is_some_and(|r| r != c.hw))
        .count();
    let manifest = serde_json::json!({
        "schema": "omega_atpu.hdl_vectors.v1",
        "generator": "cargo run -p omega_atpu --bin atpu_hdl_vectors -- --out hdl/vectors",
        "oracle": "omega_atpu::modp::check_rank_certificate_for",
        "hw_envelope": {"max_rows": HW_MAX_DIM, "max_cols": HW_MAX_DIM, "modulus_bound": HW_MODULUS_BOUND, "max_frame_words": HW_MAX_FRAME_WORDS},
        "frames": all.len(),
        "words": nwords,
        "verdicts_by_code": by_code,
        "cases_where_hw_envelope_differs_from_rust": disagree,
        "transport_only_cases": all.iter().filter(|c| c.rust.is_none()).count(),
        "sha256": {
            "frames.hex": sha(&frames),
            "expected.hex": sha(&expected),
            "demo_frames.hex": sha(&demo_frames),
            "demo_expected.hex": sha(&demo_expected),
        },
        "cases": all.iter().map(|c| serde_json::json!({
            "name": c.name,
            "words": c.words.len(),
            "rust": c.rust.map(|v| format!("{:02x}:{}:{}", v.code, v.a, v.b)),
            "hw": format!("{:02x}:{}:{}", c.hw.code, c.hw.a, c.hw.b),
        })).collect::<Vec<_>>(),
    });
    let manifest = serde_json::to_string_pretty(&manifest).unwrap() + "\n";
    vec![
        ("frames.hex", frames),
        ("expected.hex", expected),
        ("demo_frames.hex", demo_frames),
        ("demo_expected.hex", demo_expected),
        ("counts.vh", counts),
        ("manifest.json", manifest),
    ]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (mode, dir) = match args.as_slice() {
        [_, m, d] if m == "--out" || m == "--check" => (m.as_str(), Path::new(d)),
        _ => {
            eprintln!("usage: atpu_hdl_vectors --out DIR | --check DIR");
            std::process::exit(2);
        }
    };
    let files = render();
    let mut drift = 0;
    let mut checked = 0;
    for (name, body) in &files {
        let path = dir.join(name);
        if mode == "--out" {
            std::fs::create_dir_all(dir).expect("create output dir");
            std::fs::write(&path, body.as_bytes()).expect("write vector file");
            continue;
        }
        // frames.hex and expected.hex are not committed; manifest.json pins
        // their SHA-256, so --check compares them only when present.
        let generated_only = *name == "frames.hex" || *name == "expected.hex";
        match std::fs::read(&path) {
            Err(_) if generated_only => continue,
            Ok(bytes) if bytes == body.as_bytes() => checked += 1,
            _ => {
                eprintln!("DRIFT: {}", path.display());
                drift += 1;
            }
        }
    }
    if drift > 0 {
        std::process::exit(1);
    }
    let n = if mode == "--out" {
        files.len()
    } else {
        checked
    };
    println!("{mode} {}: {n} files ok", dir.display());
}
