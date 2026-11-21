//! DER-12200: the first execution of the Milestone 2 maps test on the Z/n family.
//!
//! Builds the packet `omega_codex_kernels::presentation::maps_test::zmod_packet`, runs the
//! checker on every claim and writes the receipt: the domain and bound, the terms, the
//! counts by expectation and outcome, every disagreement, and the retained counterexamples.
//! The receipt in the repository is compared byte for byte with a fresh run by
//! `tests/test_maps_test.rs`.

use omega_codex_kernels::presentation::maps_test::{run, zmod_packet, ClaimKind, Expect, Outcome, Packet, Witness};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const N_MAX: usize = 24;
pub const EXISTS_MAX: usize = 12;
pub const BUDGET: u64 = 1_000_000;
/// Run 001 (as first executed: descent predicted only on the terms m | n, d | n) and run 002
/// (descent predicted everywhere by `mod_descends_iff_general`; existence searched off terms).
pub const RECEIPTS: [(&str, bool); 2] = [
    ("dag/derivations/06_wdp_presentation/maps_test/evidence/zmod_run_001.json", false),
    ("dag/derivations/06_wdp_presentation/maps_test/evidence/zmod_run_002.json", true),
];

fn kind_name(k: &ClaimKind) -> &'static str {
    match k {
        ClaimKind::Descent { .. } => "descent",
        ClaimKind::Compression { .. } => "reduction_is_compression",
        ClaimKind::ExistsCompression { .. } => "some_compression_exists",
    }
}

fn expect_name(e: Expect) -> &'static str {
    match e {
        Expect::Holds => "holds",
        Expect::Refuted => "refuted",
        Expect::NoPrediction => "no_prediction",
    }
}

fn outcome_name(o: &Outcome) -> &'static str {
    match o {
        Outcome::Holds { .. } => "holds",
        Outcome::Refuted(_) => "refuted",
        Outcome::Unresolved { .. } => "unresolved",
    }
}

fn witness(o: &Outcome) -> Value {
    match o {
        Outcome::Refuted(Witness::DescentPair { x, y, q, rx, ry }) => {
            json!({"pair": [x, y], "report": q, "readouts": [rx, ry]})
        }
        Outcome::Refuted(Witness::NotSurjective { missed }) => json!({"missed": missed}),
        Outcome::Refuted(Witness::ActionSquare { context, x, map_then_act, act_then_map }) => {
            json!({"action_square": {"context": context, "x": x, "map_then_act": map_then_act, "act_then_map": act_then_map}})
        }
        Outcome::Refuted(Witness::ObserverSquare { x, source, target }) => {
            json!({"observer_square": {"x": x, "source": source, "target": target}})
        }
        Outcome::Refuted(Witness::NoCarrierMap { nodes }) => json!({"no_carrier_map_search_nodes": nodes}),
        Outcome::Holds { covered, .. } => json!({"rbar_covers_target": covered}),
        Outcome::Unresolved { lookups } => json!({"lookups": lookups}),
    }
}

/// One line per retained counterexample.
fn compact(o: &Outcome) -> String {
    match o {
        Outcome::Refuted(Witness::DescentPair { x, y, q, rx, ry }) => {
            format!("pair ({x}, {y}) report {q} readouts {rx} != {ry}")
        }
        Outcome::Refuted(Witness::NotSurjective { missed }) => format!("misses {missed}"),
        Outcome::Refuted(Witness::ActionSquare { context, x, map_then_act, act_then_map }) => {
            format!("action square c={context} x={x}: {act_then_map} != {map_then_act}")
        }
        Outcome::Refuted(Witness::ObserverSquare { x, source, target }) => {
            format!("observer square x={x}: {source} != {target}")
        }
        Outcome::Refuted(Witness::NoCarrierMap { nodes }) => format!("no carrier map ({nodes} search nodes)"),
        Outcome::Holds { .. } => "holds".into(),
        Outcome::Unresolved { lookups } => format!("unresolved after {lookups} lookups"),
    }
}

/// The receipt of one run of `packet`.
pub fn receipt_for(packet: &Packet) -> Result<Value, String> {
    let reports = run(packet)?;
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut disagreements = Vec::new();
    let mut refuting = Vec::new();
    let mut off_terms_descends_without_dvd = Vec::new();
    let mut off_terms_compressions_found = Vec::new();
    let mut total_lookups: u64 = 0;
    for (c, r) in packet.claims.iter().zip(reports.iter()) {
        total_lookups = total_lookups.saturating_add(r.lookups);
        let key = format!("{} / expect {} / outcome {}", kind_name(&c.kind), expect_name(c.expect), outcome_name(&r.outcome));
        *counts.entry(key).or_insert(0) += 1;
        if r.agrees == Some(false) {
            disagreements.push(json!({"claim": c.id, "expect": expect_name(c.expect), "outcome": outcome_name(&r.outcome), "witness": witness(&r.outcome)}));
        }
        // Every witness is retained for the claims bound to the theorems with divisibility
        // terms; the claims bound to `mod_descends_iff_general` are counted (their pairs are
        // re-derived by the test) so the receipt stays small.
        if c.expect == Expect::Refuted && c.lean_theorem != "mod_descends_iff_general" {
            refuting.push(json!(format!("{}: {}", c.id, compact(&r.outcome))));
        }
        // Retained control: off the terms m | n, d | n, a readout that descends although d
        // does not divide m (claims bound to the general theorem count as off the terms).
        if let (ClaimKind::ExistsCompression { .. }, Expect::NoPrediction, Outcome::Holds { found, .. }) =
            (&c.kind, c.expect, &r.outcome)
        {
            off_terms_compressions_found.push(json!(format!("{}: map {:?}", c.id, found)));
        }
        if c.expect == Expect::NoPrediction || c.lean_theorem == "mod_descends_iff_general" {
            if let (ClaimKind::Descent { map }, Outcome::Holds { .. }) = (&c.kind, &r.outcome) {
                let f = &packet.maps[*map];
                let (n, m) = (packet.pres[f.from].size, packet.pres[f.to].size);
                let d = c.params.get("d").copied().unwrap_or(0) as usize;
                if d != 0 && m % d != 0 {
                    off_terms_descends_without_dvd.push(json!(format!("n={n} m={m} d={d}")));
                }
            }
        }
    }
    Ok(json!({
        "node": "DER-12200",
        "lean_module": "OmegaCodex.ReadoutDescent",
        "checker": "omega_codex_kernels::presentation::maps_test",
        "family": packet.family,
        "domain": {"n_max": N_MAX, "exists_search_n_max": EXISTS_MAX, "budget_per_claim_lookups": packet.budget_per_claim},
        "terms": packet.terms,
        "claims": packet.claims.len(),
        "presentations": packet.pres.len(),
        "maps": packet.maps.len(),
        "total_lookups": total_lookups,
        "counts": counts,
        "disagreements": disagreements,
        "retained_counterexamples_expected_or_found_refuted": refuting,
        "off_terms_control_descends_although_d_does_not_divide_m": off_terms_descends_without_dvd,
        "off_terms_compressions_found": off_terms_compressions_found,
        "not_claimed": "Only this family, these maps and readouts, n <= 24 (existence search n <= 12). Not a verdict on the working hypothesis that the world is nothing but maps."
    }))
}

pub fn receipt(general: bool) -> Value {
    let mut v = receipt_for(&zmod_packet(N_MAX, EXISTS_MAX, BUDGET, general)).expect("the Z/n packet validates");
    v["run"] = json!(if general { "002" } else { "001" });
    v
}

pub fn render(v: &Value) -> String {
    let mut s = serde_json::to_string_pretty(v).expect("json");
    s.push('\n');
    s
}

pub fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 2 && args[1] == "--write-all" {
        let root = std::path::Path::new(&args[2]);
        for (path, general) in RECEIPTS {
            std::fs::write(root.join(path), render(&receipt(general))).expect("write receipt");
        }
        std::fs::write(root.join(HIST_RECEIPT), render(&hist_receipt())).expect("write receipt");
        std::fs::write(root.join(EXISTS_RECEIPT), render(&exists_receipt())).expect("write receipt");
    } else {
        print!("{}", render(&receipt(true)));
    }
}

/// Run 003: the histogram packet (DER-12201).
pub const HIST_RECEIPT: &str = "dag/derivations/06_wdp_presentation/maps_test/evidence/histogram_run_003.json";
pub const HIST_L_MAX: u64 = 50;

pub fn hist_receipt() -> Value {
    use omega_codex_kernels::presentation::maps_test::histogram_packet;
    let packet = histogram_packet(HIST_L_MAX, BUDGET);
    let reports = run(&packet).expect("the histogram packet validates");
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut disagreements = Vec::new();
    let mut flat_refuted = Vec::new();
    let mut flat_holds = Vec::new();
    let mut factor_without_root = Vec::new();
    let mut total_lookups: u64 = 0;
    for (c, r) in packet.claims.iter().zip(reports.iter()) {
        total_lookups = total_lookups.saturating_add(r.lookups);
        // The claim's family, from the theorem it is bound to (not from its name).
        let head = match c.lean_theorem.as_str() {
            "flat_descends_nf" => "flat along nf",
            "ev_factors_iff_root" => "ev along nf",
            _ => "flat along ev",
        };
        let key = format!("{head} / expect {} / outcome {}", expect_name(c.expect), outcome_name(&r.outcome));
        *counts.entry(key).or_insert(0) += 1;
        if r.agrees == Some(false) {
            disagreements.push(json!(format!("{}: {}", c.id, compact(&r.outcome))));
        }
        if head == "flat along ev" {
            match &r.outcome {
                Outcome::Refuted(_) => {
                    // name the witness by its histograms, not by carrier indices
                    if let Outcome::Refuted(Witness::DescentPair { x, y, .. }) = &r.outcome {
                        let f = &packet.maps[match c.kind { ClaimKind::Descent { map } => map, _ => unreachable!() }];
                        let p = c.params["p"] as usize;
                        let k = c.params["k"];
                        let hs = omega_codex_kernels::presentation::maps_test::histograms(p, k);
                        flat_refuted.push(json!(format!("{}: {:?} and {:?} share report {}", c.id, hs[*x], hs[*y], f.table[*x])));
                    }
                }
                Outcome::Holds { .. } => flat_holds.push(json!(c.id.clone())),
                Outcome::Unresolved { .. } => {}
            }
        }
        if head == "ev along nf" && c.expect == Expect::NoPrediction && matches!(r.outcome, Outcome::Holds { .. }) {
            factor_without_root.push(json!(c.id.clone()));
        }
    }
    json!({
        "node": "DER-12201",
        "run": "003",
        "lean_module": "OmegaCodex.HistogramDescent",
        "checker": "omega_codex_kernels::presentation::maps_test",
        "family": packet.family,
        "domain": {"phases_and_count_bound": [[3, 4], [5, 3], [7, 2]], "primes_below": HIST_L_MAX, "budget_per_claim_lookups": packet.budget_per_claim},
        "terms": packet.terms,
        "claims": packet.claims.len(),
        "presentations": packet.pres.len(),
        "maps": packet.maps.len(),
        "total_lookups": total_lookups,
        "counts": counts,
        "disagreements": disagreements,
        "flat_refuted_along_ev": flat_refuted,
        "flat_holds_along_ev_within_bound": flat_holds,
        "ev_factors_through_nf_without_root_relation": factor_without_root,
        "not_claimed": "Only these phases, count bounds and primes. A descent that holds within the count bound is not claimed beyond it. Not a verdict on the working hypothesis that the world is nothing but maps."
    })
}

/// Run 004: existence of a compression off the terms (OWE-10201, `compression_exists_iff_general`).
pub const EXISTS_RECEIPT: &str = "dag/derivations/06_wdp_presentation/maps_test/evidence/zmod_run_004.json";
pub const EXISTS_N_MAX: usize = 24;

pub fn exists_receipt() -> Value {
    use omega_codex_kernels::presentation::maps_test::zmod_exists_packet;
    let packet = zmod_exists_packet(EXISTS_N_MAX, BUDGET);
    let reports = run(&packet).expect("the existence packet validates");
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    let mut disagreements = Vec::new();
    let mut identity_only = Vec::new();
    let mut without_m_dividing_n: u64 = 0;
    let mut total_lookups: u64 = 0;
    for (c, r) in packet.claims.iter().zip(reports.iter()) {
        total_lookups = total_lookups.saturating_add(r.lookups);
        let (n, m, d) = (c.params["n"], c.params["m"], c.params["d"]);
        let case = if n % m != 0 {
            "m does not divide n"
        } else if m % d == 0 {
            "m | n, d | m"
        } else if m == n {
            "m = n, d does not divide m"
        } else {
            "m | n, m < n, d does not divide m"
        };
        let key = format!("{case} / expect {} / outcome {}", expect_name(c.expect), outcome_name(&r.outcome));
        *counts.entry(key).or_insert(0) += 1;
        if r.agrees == Some(false) {
            disagreements.push(json!(format!("{}: {}", c.id, compact(&r.outcome))));
        }
        if n % m != 0 && matches!(r.outcome, Outcome::Refuted(_)) {
            without_m_dividing_n += 1;
        }
        // The first compression the search finds when d does not divide m, and what map it is.
        if m % d != 0 {
            if let Outcome::Holds { found, .. } = &r.outcome {
                let is_identity = found.iter().enumerate().all(|(i, &v)| i == v);
                identity_only.push(json!(if is_identity { format!("{}: the identity", c.id) } else { format!("{}: map {:?}", c.id, found) }));
            }
        }
    }
    json!({
        "node": "DER-12202",
        "run": "004",
        "lean_module": "OmegaCodex.ReadoutDescent",
        "lean_theorem": "compression_exists_iff_general",
        "checker": "omega_codex_kernels::presentation::maps_test",
        "family": packet.family,
        "domain": {"n_max": EXISTS_N_MAX, "budget_per_claim_lookups": packet.budget_per_claim},
        "terms": packet.terms,
        "claims": packet.claims.len(),
        "presentations": packet.pres.len(),
        "total_lookups": total_lookups,
        "counts": counts,
        "disagreements": disagreements,
        "refuted_with_m_not_dividing_n": without_m_dividing_n,
        "first_compression_found_with_d_not_dividing_m": identity_only,
        "not_claimed": "Only this family and n <= 24 in the run; the Lean statement covers every n. Not a verdict on the working hypothesis that the world is nothing but maps."
    })
}
