//! DER-12200 (OmegaCodex.ReadoutDescent): the maps test of Milestone 2, as a checker for a
//! typed packet of finite presentations, carrier maps, readouts, claims and terms.
//!
//! What the checker decides, for each claim, from the tables alone:
//! - `Descent { map, readout }`: whether `q(x) = q(y)` forces `r(x) = r(y)` on the whole
//!   source carrier. On a pass it builds `r_bar` on the report image and re-checks
//!   `r = r_bar ∘ q` in a second pass; on a failure it returns the first refuting pair.
//! - `Compression { map }`: whether the given carrier map is surjective and commutes with
//!   every action and the observer (DER-600 `Compression`); a failure names the broken
//!   square.
//! - `ExistsCompression { from, to }`: whether any carrier map is a compression, by
//!   exhaustive backtracking under the packet's lookup budget; exhaustion is `Unresolved`.
//!
//! The packet's own expectations are compared with these outcomes; they never decide one.
//! A packet is refused unless every claim is bound to a source (Lean module and theorem
//! name), the terms list is non-empty, the tables are in range, and at least one claim is a
//! negative control (expected refuted). A word scan of the sources is not done here and
//! would supply no verdict. Provenance: new. No floats.

/// A finite presentation: carrier `0..size`, actions `act[c][x]`, readout `obs[x]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pres {
    pub name: String,
    pub size: usize,
    pub act: Vec<Vec<usize>>,
    pub obs: Vec<u64>,
}

/// A carrier map between two presentations of the packet, as a table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierMap {
    pub name: String,
    pub from: usize,
    pub to: usize,
    pub table: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Holds,
    Refuted,
    /// The source theorem's terms do not cover this claim; the outcome is recorded only.
    NoPrediction,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    /// The readout of presentation `map.from` descends along `map`.
    Descent { map: usize },
    Compression { map: usize },
    ExistsCompression { from: usize, to: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub id: String,
    /// The claim's parameters by name (`n`, `m`, `d` for Z/n; `p`, `k`, `l`, `z` for
    /// histograms), so that readers of a report need not parse `id`.
    pub params: std::collections::BTreeMap<String, u64>,
    pub kind: ClaimKind,
    pub expect: Expect,
    pub lean_module: String,
    pub lean_theorem: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    pub family: String,
    pub terms: Vec<String>,
    pub pres: Vec<Pres>,
    pub maps: Vec<CarrierMap>,
    pub claims: Vec<Claim>,
    /// Lookup budget per claim (table reads); the resource model of the packet.
    pub budget_per_claim: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    /// Equal report `q`, unequal readouts `rx != ry`.
    DescentPair { x: usize, y: usize, q: usize, rx: u64, ry: u64 },
    NotSurjective { missed: usize },
    ActionSquare { context: usize, x: usize, map_then_act: usize, act_then_map: usize },
    ObserverSquare { x: usize, source: u64, target: u64 },
    /// Exhaustive search found no compression.
    NoCarrierMap { nodes: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// For `Descent`, `rbar[y]` on the report image (`None` off the image) and whether the
    /// image covers the target carrier. For `ExistsCompression`, the map found.
    Holds { rbar: Vec<Option<u64>>, covered: bool, found: Vec<usize> },
    Refuted(Witness),
    Unresolved { lookups: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimReport {
    pub id: String,
    pub outcome: Outcome,
    pub expect: Expect,
    /// `None` for `NoPrediction`; otherwise whether the outcome agrees with the expectation.
    pub agrees: Option<bool>,
    pub lookups: u64,
}

pub fn validate(p: &Packet) -> Result<(), String> {
    if p.terms.is_empty() || p.terms.iter().any(|t| t.trim().is_empty()) {
        return Err("terms list empty or has an empty entry".into());
    }
    for (i, pr) in p.pres.iter().enumerate() {
        if pr.size == 0 {
            return Err(format!("presentation {i}: empty carrier"));
        }
        if pr.obs.len() != pr.size {
            return Err(format!("presentation {i}: readout table length"));
        }
        if pr.act.len() != p.pres[0].act.len() {
            return Err(format!("presentation {i}: context count differs"));
        }
        for row in &pr.act {
            if row.len() != pr.size || row.iter().any(|&y| y >= pr.size) {
                return Err(format!("presentation {i}: action table out of range"));
            }
        }
    }
    for (i, f) in p.maps.iter().enumerate() {
        if f.from >= p.pres.len() || f.to >= p.pres.len() {
            return Err(format!("map {i}: endpoint out of range"));
        }
        let (n, m) = (p.pres[f.from].size, p.pres[f.to].size);
        if f.table.len() != n || f.table.iter().any(|&y| y >= m) {
            return Err(format!("map {i}: table out of range"));
        }
    }
    let mut negative = false;
    for c in &p.claims {
        if c.lean_module.trim().is_empty() || c.lean_theorem.trim().is_empty() {
            return Err(format!("claim {}: no source binding", c.id));
        }
        match c.kind {
            ClaimKind::Descent { map } | ClaimKind::Compression { map } => {
                if map >= p.maps.len() {
                    return Err(format!("claim {}: map out of range", c.id));
                }
            }
            ClaimKind::ExistsCompression { from, to } => {
                if from >= p.pres.len() || to >= p.pres.len() {
                    return Err(format!("claim {}: presentation out of range", c.id));
                }
            }
        }
        negative |= c.expect == Expect::Refuted;
    }
    if !negative {
        return Err("no negative control: some claim must be expected refuted".into());
    }
    Ok(())
}

/// Budgeted lookup counter.
struct Meter {
    used: u64,
    cap: u64,
}

impl Meter {
    fn tick(&mut self, k: u64) -> bool {
        self.used = self.used.saturating_add(k);
        self.used <= self.cap
    }
}

fn descent(q: &[usize], target: usize, r: &[u64], meter: &mut Meter) -> Option<Outcome> {
    let mut rbar: Vec<Option<u64>> = vec![None; target];
    let mut first: Vec<usize> = vec![0; target];
    for x in 0..q.len() {
        if !meter.tick(2) {
            return None;
        }
        let y = q[x];
        match rbar[y] {
            None => {
                rbar[y] = Some(r[x]);
                first[y] = x;
            }
            Some(v) if v != r[x] => {
                return Some(Outcome::Refuted(Witness::DescentPair {
                    x: first[y],
                    y: x,
                    q: y,
                    rx: v,
                    ry: r[x],
                }))
            }
            Some(_) => {}
        }
    }
    // Second pass: r = rbar ∘ q, read off the constructed table.
    for x in 0..q.len() {
        if !meter.tick(2) {
            return None;
        }
        if rbar[q[x]] != Some(r[x]) {
            return Some(Outcome::Refuted(Witness::DescentPair { x, y: x, q: q[x], rx: r[x], ry: r[x] }));
        }
    }
    let covered = rbar.iter().all(|v| v.is_some());
    Some(Outcome::Holds { rbar, covered, found: Vec::new() })
}

fn compression(p: &Pres, t: &Pres, f: &[usize], meter: &mut Meter) -> Option<Outcome> {
    let mut hit = vec![false; t.size];
    for x in 0..p.size {
        if !meter.tick(1) {
            return None;
        }
        hit[f[x]] = true;
    }
    if let Some(missed) = hit.iter().position(|&h| !h) {
        return Some(Outcome::Refuted(Witness::NotSurjective { missed }));
    }
    for (c, row) in p.act.iter().enumerate() {
        for x in 0..p.size {
            if !meter.tick(4) {
                return None;
            }
            let a = f[row[x]];
            let b = t.act[c][f[x]];
            if a != b {
                return Some(Outcome::Refuted(Witness::ActionSquare {
                    context: c,
                    x,
                    map_then_act: b,
                    act_then_map: a,
                }));
            }
        }
    }
    for x in 0..p.size {
        if !meter.tick(2) {
            return None;
        }
        if t.obs[f[x]] != p.obs[x] {
            return Some(Outcome::Refuted(Witness::ObserverSquare { x, source: p.obs[x], target: t.obs[f[x]] }));
        }
    }
    Some(Outcome::Holds { rbar: Vec::new(), covered: true, found: f.to_vec() })
}

/// Exhaustive search for a compression `p -> t`, assigning `f(0), f(1), ...` in order and
/// pruning on the observer square and on every action square whose ends are assigned.
fn exists_compression(p: &Pres, t: &Pres, meter: &mut Meter) -> Option<Outcome> {
    let mut f: Vec<Option<usize>> = vec![None; p.size];
    let mut nodes: u64 = 0;
    fn consistent(p: &Pres, t: &Pres, f: &[Option<usize>], x: usize, meter: &mut Meter) -> Option<bool> {
        let fx = f[x].unwrap_or(0);
        if !meter.tick(2) {
            return None;
        }
        if t.obs[fx] != p.obs[x] {
            return Some(false);
        }
        for (c, row) in p.act.iter().enumerate() {
            // square at x, and at every z with act(z) = x
            if !meter.tick(2) {
                return None;
            }
            if let Some(fy) = f[row[x]] {
                if fy != t.act[c][fx] {
                    return Some(false);
                }
            }
            for z in 0..x {
                if !meter.tick(2) {
                    return None;
                }
                if row[z] == x {
                    if let Some(fz) = f[z] {
                        if t.act[c][fz] != fx {
                            return Some(false);
                        }
                    }
                }
            }
        }
        Some(true)
    }
    fn go(
        p: &Pres,
        t: &Pres,
        f: &mut Vec<Option<usize>>,
        x: usize,
        nodes: &mut u64,
        meter: &mut Meter,
    ) -> Option<bool> {
        if x == p.size {
            let mut hit = vec![false; t.size];
            for v in f.iter() {
                hit[v.unwrap_or(0)] = true;
            }
            return Some(hit.iter().all(|&h| h));
        }
        for v in 0..t.size {
            *nodes += 1;
            f[x] = Some(v);
            match consistent(p, t, f, x, meter) {
                None => return None,
                Some(false) => {}
                Some(true) => match go(p, t, f, x + 1, nodes, meter) {
                    None => return None,
                    Some(true) => return Some(true),
                    Some(false) => {}
                },
            }
        }
        f[x] = None;
        Some(false)
    }
    match go(p, t, &mut f, 0, &mut nodes, meter)? {
        true => {
            let found: Vec<usize> = f.iter().map(|v| v.unwrap_or(0)).collect();
            // Independent re-check of the found map with the table checker.
            compression(p, t, &found, meter)
        }
        false => Some(Outcome::Refuted(Witness::NoCarrierMap { nodes })),
    }
}

/// Runs every claim of a validated packet.
pub fn run(p: &Packet) -> Result<Vec<ClaimReport>, String> {
    validate(p)?;
    let mut out = Vec::with_capacity(p.claims.len());
    for c in &p.claims {
        let mut meter = Meter { used: 0, cap: p.budget_per_claim };
        let outcome = match c.kind {
            ClaimKind::Descent { map } => {
                let f = &p.maps[map];
                descent(&f.table, p.pres[f.to].size, &p.pres[f.from].obs, &mut meter)
            }
            ClaimKind::Compression { map } => {
                let f = &p.maps[map];
                compression(&p.pres[f.from], &p.pres[f.to], &f.table, &mut meter)
            }
            ClaimKind::ExistsCompression { from, to } => exists_compression(&p.pres[from], &p.pres[to], &mut meter),
        }
        .unwrap_or(Outcome::Unresolved { lookups: meter.used });
        let agrees = match (c.expect, &outcome) {
            (Expect::NoPrediction, _) => None,
            (_, Outcome::Unresolved { .. }) => Some(false),
            (Expect::Holds, Outcome::Holds { .. }) => Some(true),
            (Expect::Refuted, Outcome::Refuted(_)) => Some(true),
            _ => Some(false),
        };
        out.push(ClaimReport { id: c.id.clone(), outcome, expect: c.expect, agrees, lookups: meter.used });
    }
    Ok(out)
}

/// The cyclic presentation `(Z/n, step, mod d)` of the Lean module (`cyc`). `None` when
/// `n = 0` (Lean needs `0 < N`) or `d = 0` (no readout modulus).
pub fn cyc(n: usize, d: u64) -> Option<Pres> {
    if n == 0 || d == 0 {
        return None;
    }
    Some(Pres {
        name: format!("Z/{n} step, readout mod {d}"),
        size: n,
        act: vec![(0..n).map(|x| (x + 1) % n).collect()],
        obs: (0..n as u64).map(|x| x % d).collect(),
    })
}

/// The reduction table `x -> x mod m` on `0..n`. `None` when `m = 0`.
pub fn reduction(n: usize, m: usize) -> Option<Vec<usize>> {
    if m == 0 {
        return None;
    }
    Some((0..n).map(|x| x % m).collect())
}

/// `(name, value)` pairs as a claim's parameter map.
pub fn params(kv: &[(&str, u64)]) -> std::collections::BTreeMap<String, u64> {
    kv.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

/// Lean module the Z/N packet is bound to.
pub const ZMOD_MODULE: &str = "OmegaCodex.ReadoutDescent";

fn divides(a: usize, b: usize) -> bool {
    a != 0 && b % a == 0
}

/// The first execution packet: the Z/n family for `1 <= n <= n_max`.
///
/// - Descent of `x mod d` along `x mod m` for every `1 <= m, d <= n`. With `m | n` and
///   `d | n` the expectation is `mod_descends_iff` (holds iff `d | m`); otherwise the terms
///   of that theorem fail and the outcome is recorded with no prediction.
/// - For `n <= exists_max` and `m | n`, `d | n`: the reduction as a compression of
///   `cyc n d` onto `cyc m d` (`reduction` / `no_compression`), and existence of any
///   compression by exhaustive search (`compression_exists_iff`).
///
/// `general = false` is run 001 as first executed. `general = true` is run 002: every
/// descent claim is predicted by `mod_descends_iff_general` (holds iff `d | m` or `n <= m`),
/// and for `n <= exists_max` existence is also searched off the terms, with no prediction.
pub fn zmod_packet(n_max: usize, exists_max: usize, budget_per_claim: u64, general: bool) -> Packet {
    let mut pres: Vec<Pres> = Vec::new();
    let mut index = std::collections::BTreeMap::new();
    let mut pres_id = |n: usize, d: usize, pres: &mut Vec<Pres>| -> usize {
        *index.entry((n, d)).or_insert_with(|| {
            pres.push(cyc(n, d as u64).expect("n >= 1 and d >= 1 in the packet loops"));
            pres.len() - 1
        })
    };
    let mut maps = Vec::new();
    let mut claims = Vec::new();
    for n in 1..=n_max {
        for m in 1..=n {
            for d in 1..=n {
                let src = pres_id(n, d, &mut pres);
                let tgt = pres_id(m, d, &mut pres);
                maps.push(CarrierMap { name: format!("Z/{n} -> Z/{m}"), from: src, to: tgt, table: reduction(n, m).expect("m >= 1 in the packet loop") });
                let ps = params(&[("n", n as u64), ("m", m as u64), ("d", d as u64)]);
                let map = maps.len() - 1;
                let in_terms = divides(m, n) && divides(d, n);
                let expect = match (in_terms, divides(d, m)) {
                    (false, _) => Expect::NoPrediction,
                    (true, true) => Expect::Holds,
                    (true, false) => Expect::Refuted,
                };
                let (descent_expect, descent_theorem) = if general && !in_terms {
                    let e = if divides(d, m) || n <= m { Expect::Holds } else { Expect::Refuted };
                    (e, "mod_descends_iff_general")
                } else {
                    (expect, "mod_descends_iff")
                };
                claims.push(Claim {
                    id: format!("descent n={n} m={m} d={d}"),
                    params: ps.clone(),
                    kind: ClaimKind::Descent { map },
                    expect: descent_expect,
                    lean_module: ZMOD_MODULE.into(),
                    lean_theorem: descent_theorem.into(),
                });
                if general && !in_terms && n <= exists_max {
                    claims.push(Claim {
                        id: format!("exists off terms n={n} m={m} d={d}"),
                        params: ps.clone(),
                        kind: ClaimKind::ExistsCompression { from: src, to: tgt },
                        expect: Expect::NoPrediction,
                        lean_module: ZMOD_MODULE.into(),
                        lean_theorem: "compression_exists_iff".into(),
                    });
                }
                if in_terms && n <= exists_max {
                    claims.push(Claim {
                        id: format!("reduction n={n} m={m} d={d}"),
                        params: ps.clone(),
                        kind: ClaimKind::Compression { map },
                        expect,
                        lean_module: ZMOD_MODULE.into(),
                        lean_theorem: if expect == Expect::Holds { "reduction" } else { "no_compression" }.into(),
                    });
                    claims.push(Claim {
                        id: format!("exists n={n} m={m} d={d}"),
                        params: ps.clone(),
                        kind: ClaimKind::ExistsCompression { from: src, to: tgt },
                        expect,
                        lean_module: ZMOD_MODULE.into(),
                        lean_theorem: "compression_exists_iff".into(),
                    });
                }
            }
        }
    }
    Packet {
        family: format!(
            "Z/n, 1 <= n <= {n_max}, one context (step), report x mod m, readout x mod d{}",
            if general { "; descent predicted by the general theorem" } else { "" }
        ),
        terms: vec![
            "finite carrier 0..n, n >= 1, with the step x -> x+1 mod n as the one context".into(),
            "report x mod m and readout x mod d read on representatives 0..n-1".into(),
            "m | n: the reduction is a map of the family".into(),
            "d | n: the readout belongs to Z/n, not to its representatives".into(),
            "decidable equality of readout values (u64)".into(),
            "resource model: table lookups per claim, capped by budget_per_claim".into(),
        ],
        pres,
        maps,
        claims,
        budget_per_claim,
    }
}

/// Run 004 (OWE-10201): existence of a compression `cyc n d -> cyc m d` with no
/// divisibility terms, for every `1 <= m <= n <= n_max` and `1 <= d <= n`, each claim
/// predicted by `compression_exists_iff_general`: some compression exists iff `m | n` and
/// (`d | m` or `m = n`). The search is over every carrier map, not only offsets.
pub fn zmod_exists_packet(n_max: usize, budget_per_claim: u64) -> Packet {
    let mut pres: Vec<Pres> = Vec::new();
    let mut index = std::collections::BTreeMap::new();
    let mut pres_id = |n: usize, d: usize, pres: &mut Vec<Pres>| -> usize {
        *index.entry((n, d)).or_insert_with(|| {
            pres.push(cyc(n, d as u64).expect("n >= 1 and d >= 1 in the packet loops"));
            pres.len() - 1
        })
    };
    let mut claims = Vec::new();
    for n in 1..=n_max {
        for m in 1..=n {
            for d in 1..=n {
                let src = pres_id(n, d, &mut pres);
                let tgt = pres_id(m, d, &mut pres);
                let holds = divides(m, n) && (divides(d, m) || m == n);
                claims.push(Claim {
                    id: format!("exists n={n} m={m} d={d}"),
                    params: params(&[("n", n as u64), ("m", m as u64), ("d", d as u64)]),
                    kind: ClaimKind::ExistsCompression { from: src, to: tgt },
                    expect: if holds { Expect::Holds } else { Expect::Refuted },
                    lean_module: ZMOD_MODULE.into(),
                    lean_theorem: "compression_exists_iff_general".into(),
                });
            }
        }
    }
    Packet {
        family: format!("Z/n, 1 <= n <= {n_max}, one context (step), readout x mod d; existence of any compression Z/n -> Z/m"),
        terms: vec![
            "finite carrier 0..n, n >= 1, with the step x -> x+1 mod n as the one context".into(),
            "readout x mod d read on representatives 0..n-1, on source and target".into(),
            "no divisibility terms: m | n and d | n are not assumed".into(),
            "decidable equality of readout values (u64)".into(),
            "resource model: table lookups per claim, capped by budget_per_claim".into(),
        ],
        pres,
        maps: Vec::new(),
        claims,
        budget_per_claim,
    }
}

/// Lean module the histogram packet is bound to (DER-12201).
pub const HIST_MODULE: &str = "OmegaCodex.HistogramDescent";

fn is_prime(n: u64) -> bool {
    n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

/// `Φ_p(z) mod l = (1 + z + ... + z^(p-1)) mod l`. `None` when `l = 0`; every step stays
/// below `l^2`, so no overflow for `l < 2^32`, and `None` above that.
pub fn phi_mod(p: usize, z: u64, l: u64) -> Option<u64> {
    if l == 0 || l > u64::from(u32::MAX) {
        return None;
    }
    let (mut s, mut w) = (0u64, 1u64 % l);
    let z = z % l;
    for _ in 0..p {
        s = (s + w) % l;
        w = (w * z) % l;
    }
    Some(s)
}

/// `Σ c_j z^j mod l`, with `c_j` in `0..=k` (no negative entries on this carrier). `None`
/// when `l = 0` or `l >= 2^32` (the same bound as `phi_mod`).
pub fn ev_mod(c: &[u64], z: u64, l: u64) -> Option<u64> {
    if l == 0 || l > u64::from(u32::MAX) {
        return None;
    }
    let (mut s, mut w) = (0u64, 1u64 % l);
    let z = z % l;
    for &cj in c {
        s = (s + (cj % l) * w) % l;
        w = (w * z) % l;
    }
    Some(s)
}

/// The histograms `0..=k` on `p` phases, in base-`k+1` order.
pub fn histograms(p: usize, k: u64) -> Vec<Vec<u64>> {
    let b = k + 1;
    let total = b.pow(p as u32);
    (0..total)
        .map(|mut t| {
            (0..p)
                .map(|_| {
                    let d = t % b;
                    t /= b;
                    d
                })
                .collect()
        })
        .collect()
}

/// The characteristic-zero report `nf c = (c_j - c_{p-1})_j`, as an index into the list of
/// distinct normal forms met on the carrier.
fn nf_table(hs: &[Vec<u64>]) -> (Vec<usize>, usize) {
    let mut index: std::collections::BTreeMap<Vec<i64>, usize> = std::collections::BTreeMap::new();
    let mut table = Vec::with_capacity(hs.len());
    for c in hs {
        let last = *c.last().unwrap_or(&0) as i64;
        let key: Vec<i64> = c.iter().map(|&x| x as i64 - last).collect();
        let n = index.len();
        table.push(*index.entry(key).or_insert(n));
    }
    let n = index.len();
    (table, n)
}

/// The second execution packet: histograms of `p` phases (`p` = 3, 5, 7, counts up to
/// `k_of(p)`), readout `Flat`, the characteristic-zero report `nf`, and for every prime
/// `l < l_max` and every `z` in `2..l` the report `ev mod l`.
///
/// Claims: `Flat` descends along `nf` (`flat_descends_nf`); `ev mod l` descends along `nf`
/// iff the root relation `Φ_p(z) ≡ 0 mod l` holds (`ev_factors_iff_root`); `Flat` along `ev mod l` is predicted only for the pinned pair
/// `p = 5, l = 11, z = 3` (`flat_not_descends_f11`, refuted) and recorded otherwise.
pub fn histogram_packet(l_max: u64, budget_per_claim: u64) -> Packet {
    let mut pres = Vec::new();
    let mut maps = Vec::new();
    let mut claims = Vec::new();
    let claim = |id: String, ps: std::collections::BTreeMap<String, u64>, kind, expect, thm: &str| Claim {
        id,
        params: ps,
        kind,
        expect,
        lean_module: HIST_MODULE.into(),
        lean_theorem: thm.into(),
    };
    for (p, k) in [(3usize, 4u64), (5, 3), (7, 2)] {
        let hs = histograms(p, k);
        let flat: Vec<u64> = hs.iter().map(|c| u64::from(c.iter().all(|&x| x == c[0]))).collect();
        let (nf, nf_size) = nf_table(&hs);
        let src = pres.len();
        pres.push(Pres { name: format!("histograms p={p} k={k}, readout Flat"), size: hs.len(), act: vec![], obs: flat });
        let nf_pres = pres.len();
        pres.push(Pres { name: format!("nf p={p}"), size: nf_size, act: vec![], obs: vec![0; nf_size] });
        maps.push(CarrierMap { name: format!("nf p={p}"), from: src, to: nf_pres, table: nf.clone() });
        claims.push(claim(format!("flat along nf p={p} k={k}"), params(&[("p", p as u64), ("k", k)]), ClaimKind::Descent { map: maps.len() - 1 }, Expect::Holds, "flat_descends_nf"));
        for l in (2..l_max).filter(|&l| is_prime(l)) {
            let lp = pres.len();
            pres.push(Pres { name: format!("F_{l}"), size: l as usize, act: vec![], obs: vec![0; l as usize] });
            for z in 2..l {
                let ev: Vec<usize> = hs.iter().map(|c| ev_mod(c, z, l).expect("prime l >= 2") as usize).collect();
                let root = phi_mod(p, z, l) == Some(0);
                let ps = params(&[("p", p as u64), ("k", k), ("l", l), ("z", z)]);
                // ev mod l as the readout of the histogram carrier, along nf.
                let evp = pres.len();
                pres.push(Pres {
                    name: format!("histograms p={p} k={k}, readout ev at {z} mod {l}"),
                    size: hs.len(),
                    act: vec![],
                    obs: ev.iter().map(|&v| v as u64).collect(),
                });
                maps.push(CarrierMap { name: format!("nf p={p} (ev {z} mod {l})"), from: evp, to: nf_pres, table: nf.clone() });
                let e = if root { Expect::Holds } else { Expect::Refuted };
                let thm = "ev_factors_iff_root";
                claims.push(claim(format!("ev along nf p={p} l={l} z={z} root={root}"), ps.clone(), ClaimKind::Descent { map: maps.len() - 1 }, e, thm));
                if root {
                    maps.push(CarrierMap { name: format!("ev {z} mod {l}"), from: src, to: lp, table: ev });
                    let pinned = p == 5 && l == 11 && z == 3;
                    let (e, thm) = if pinned {
                        (Expect::Refuted, "flat_not_descends_f11")
                    } else {
                        (Expect::NoPrediction, "reduction_loses_the_fibre")
                    };
                    claims.push(claim(format!("flat along ev p={p} k={k} l={l} z={z}"), ps.clone(), ClaimKind::Descent { map: maps.len() - 1 }, e, thm));
                }
            }
        }
    }
    Packet {
        family: format!("histograms on p = 3, 5, 7 phases; Z[x]/(1+...+x^(p-1)) and F_l for primes l < {l_max}"),
        terms: vec![
            "finite carrier: count vectors on p phases with entries 0..=k (k = 4, 3, 2 for p = 3, 5, 7)".into(),
            "readout Flat: every count equals the first".into(),
            "characteristic-zero report nf c = (c_j - c_{p-1})_j, read as Z[x]/(1+x+...+x^(p-1))".into(),
            "finite-field report: sum c_j z^j mod l; root relation Phi_p(z) = 0 mod l where predicted".into(),
            "no actions: the presentations here carry readouts only".into(),
            "resource model: table lookups per claim, capped by budget_per_claim".into(),
        ],
        pres,
        maps,
        claims,
        budget_per_claim,
    }
}
