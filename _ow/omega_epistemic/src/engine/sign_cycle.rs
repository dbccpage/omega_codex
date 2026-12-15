use super::report::InvestigationReport;

use crate::authority::{ExactVerdict, Ledger};
use crate::sign::{BlockSpin, GaugeCheck, OrbitCount, SignedGraph};

/// Frustrated triangle: gauge invariance, block-spin erasure, fenced orbit count.
///
/// No provider is consulted. A refusal of the orbit count is an obligation
/// and is not recorded as zero orbits.
pub fn run_sign_cycle() -> InvestigationReport {
    let mut ledger = Ledger::new();
    let mut narrative: Vec<String> = Vec::new();
    let mut verdicts: Vec<ExactVerdict> = Vec::new();
    let mut obligations: Vec<String> = Vec::new();
    let mut retained: Vec<String> = Vec::new();

    let graph = SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)])
        .expect("frustrated triangle");
    let cycle = [0usize, 1, 2];

    ledger.propose(
        "sign.gauge",
        "frustrated triangle, cycle [0,1,2], every vertex gauge",
    );
    match graph.gauge_invariance(&cycle) {
        Ok(GaugeCheck::Invariant { parity, gauges }) => {
            ledger.evaluate(
                "sign.gauge",
                &format!("parity {parity} unchanged across {gauges} gauges"),
            );
            let verdict = ExactVerdict::CycleSignInvariant { parity, gauges };
            ledger.accept(&verdict, "sign.gauge");
            verdicts.push(verdict);
            narrative.push(format!(
                "Gauge: parity {parity} is unchanged across all {gauges} vertex gauges"
            ));
            narrative.push(
                "The gauge on each edge is s'_uv = s_uv XOR g_u XOR g_v".into(),
            );
        }
        Ok(other) => {
            ledger.evaluate("sign.gauge", "gauge check returned no invariant");
            ledger.reject("sign.gauge", &format!("{other:?}"));
            obligations.push(format!("gauge check unresolved: {other:?}"));
        }
        Err(err) => {
            ledger.evaluate("sign.gauge", "gauge check failed before enumeration");
            ledger.reject("sign.gauge", &err.to_string());
            obligations.push(format!("gauge check error: {err}"));
        }
    }

    ledger.propose(
        "sign.block-spin",
        "blocks [0,0,1] forget the edge inside the first block",
    );
    match graph.block_spin(&[0, 0, 1], &[&cycle]) {
        Ok(outcomes) => match outcomes.as_slice() {
            [BlockSpin::Erased { fine_parity, reason }] => {
                ledger.evaluate(
                    "sign.block-spin",
                    &format!("fine parity {fine_parity}: {reason}"),
                );
                ledger.refusal(
                    "sign.preservation",
                    "preservation refused: the protected cycle has no coarse image",
                );
                let verdict = ExactVerdict::CycleSignErased {
                    fine_parity: *fine_parity,
                };
                ledger.accept(&verdict, "sign.block-spin");
                verdicts.push(verdict);
                narrative.push(format!(
                    "Block-spin labels [0, 0, 1] forget the internal edge. {reason}. Fine parity {fine_parity}"
                ));
            }
            other => {
                ledger.evaluate("sign.block-spin", "expected an erasure of the odd cycle");
                ledger.reject("sign.block-spin", &format!("{other:?}"));
                obligations.push("block-spin did not erase the frustrated cycle".into());
            }
        },
        Err(err) => {
            ledger.evaluate("sign.block-spin", "block-spin failed");
            ledger.reject("sign.block-spin", &err.to_string());
            obligations.push(format!("block-spin error: {err}"));
        }
    }

    match graph.block_spin(&[0, 1, 2], &[&cycle]) {
        Ok(outcomes) => match outcomes.as_slice() {
            [BlockSpin::Preserved { fine_parity, coarse_parity }] => {
                retained.push(format!(
                    "identity blocks [0, 1, 2] preserve parity {fine_parity} as coarse parity {coarse_parity}"
                ));
                narrative.push(format!(
                    "Identity blocks keep the same cycle: fine parity {fine_parity}, coarse parity {coarse_parity}"
                ));
            }
            other => obligations.push(format!("identity blocks unresolved: {other:?}")),
        },
        Err(err) => obligations.push(format!("identity block-spin error: {err}")),
    }

    ledger.propose(
        "sign.orbits",
        "edge signings of the triangle under the vertex gauge group",
    );
    match graph.gauge_orbits() {
        OrbitCount::Counted { orbits, group_order } => {
            ledger.evaluate(
                "sign.orbits",
                &format!(
                    "{orbits} orbits, group order {group_order}; enumeration agrees with Burnside"
                ),
            );
            let verdict = ExactVerdict::SignSectorOrbits { orbits, group_order };
            ledger.accept(&verdict, "sign.orbits");
            verdicts.push(verdict);
            narrative.push(format!(
                "Orbit count: {orbits} orbits of edge signings, gauge group order {group_order}"
            ));
        }
        OrbitCount::Refused { reason } => {
            ledger.evaluate("sign.orbits", reason);
            ledger.reject("sign.orbits", reason);
            ledger.obligation("sign.orbits", reason);
            obligations.push(reason.to_string());
            narrative.push(format!("Orbit count refused: {reason}"));
        }
    }

    obligations.push("a checked triangle does not settle the fermion sign problem".into());
    obligations.push(
        "orbit counts on graphs with more than 6 vertices or more than 12 edges stay refused; this triangle is inside the fence".into(),
    );

    let unaccounted = ledger.unaccounted_proposals();
    if unaccounted > 0 {
        obligations.push(format!(
            "{unaccounted} proposals unaccounted (ledger invariant)"
        ));
    }
    let receipts = ledger.to_jsonl();
    InvestigationReport {
        title: "Sign cycle: gauge invariance, block-spin erasure, fenced orbit count".into(),
        domain: "signed graphs",
        narrative,
        verdicts,
        obligations,
        retained_alternatives: retained,
        provider: "none (exact discrete arithmetic)",
        provider_calls: 0,
        receipts_digest: crate::rng::digest_str(&receipts),
        receipts,
    }
}

