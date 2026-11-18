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
    ("dag/derivations/06_wdp_presentation/maps_test/zmod_run_001.json", false),
    ("dag/derivations/06_wdp_presentation/maps_test/zmod_run_002.json", true),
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
                let d = c.id.rsplit("d=").next().and_then(|s| s.parse::<usize>().ok()).unwrap_or(0);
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
    } else {
        print!("{}", render(&receipt(true)));
    }
}
