//! Hops 3 and 4 of the multi-hop pipeline (CODA_MUR representation transport and
//! the observer freshness poset) and the two end-to-end pipelines.
//!
//! Ports `CodaMurHopSpec`, `CodaMurTransportStageReceipt`,
//! `ObserverPosetStageReceipt`, `MultiHopCompositionReceipt`,
//! `ExtendedMultiHopCompositionReceipt`, `evaluate_stage3_coda_mur_chain`,
//! `evaluate_stage4_observer_freshness_poset`, `run_multi_hop_pipeline` and
//! `run_extended_multi_hop_pipeline` from `normal_forms/multi_hop_composition.py`.
//! Observer freshness itself is the port of `domain/reconciliation.py`
//! (the same logic as `observer_freshness_example.py`).

use std::collections::BTreeSet;

use serde_json::{json, Map, Value};

use crate::cochain::bqnf_validator::{BqnfBoundary, BqnfCdcEvent};
use crate::cochain::pyval::{py_iter, py_key, py_str, PyError, PyKey};
use crate::domain::pyfmt::list_repr_str;
use crate::domain::reconciliation::{evaluate_freshness, verify_observer_lattice_monotonicity, ObserverSpec};
use crate::domain::relational::RelationalSchema;

use super::ledger::{verify_loss_ledger_integrity, Row, CODA_MUR_TRIGGER_ID};
use super::pyhelp::{float_get_or_zero, from_domain, get_or_null, str_tuple_repr};
use super::relational_hop::{encode_composite_group_key, evaluate_stage1_relational_synthesis, RelationalSynthesisStageReceipt};
use super::stream_hops::{
    compute_boundary_group_totals, evaluate_stage2_bqnf_stream, evaluate_stage2b_cochain_extrema_quantiles,
    BqnfStreamStageReceipt, CochainExtremaQuantileStageReceipt, CochainOptions, GroupState, GroupTotals,
    SalesCochainCdcSpec,
};

/// One representation transport hop F_j: Rep_{j-1} -> Rep_j.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CodaMurHopSpec {
    pub hop_id: String,
    pub source_heading: Vec<String>,
    pub target_heading: Vec<String>,
    pub group_attribute: String,
    pub value_attribute: String,
    pub group_attributes: Option<Vec<String>>,
    pub predicate_attribute: Option<String>,
    pub predicate_expected_value: Option<String>,
    pub loss_ledger: Option<Value>,
    pub target_verifier: Option<Value>,
    pub injected_target_tamper_delta: f64,
}

impl CodaMurHopSpec {
    /// A hop with the required fields and every optional field at its Python default.
    pub fn new<S: AsRef<str>>(hop_id: &str, source: &[S], target: &[S], group_attribute: &str, value_attribute: &str) -> Self {
        CodaMurHopSpec {
            hop_id: hop_id.to_string(),
            source_heading: source.iter().map(|s| s.as_ref().to_string()).collect(),
            target_heading: target.iter().map(|s| s.as_ref().to_string()).collect(),
            group_attribute: group_attribute.to_string(),
            value_attribute: value_attribute.to_string(),
            ..Default::default()
        }
    }
}

/// Receipt of Hop 3 (single or multi-hop CODA_MUR transport).
#[derive(Clone, Debug, PartialEq)]
pub struct CodaMurTransportStageReceipt {
    pub local_route: String,
    pub canonical_terminal: String,
    pub obstruction_class: String,
    pub commutation_verified: bool,
    pub composed_erased_attributes: Vec<String>,
    pub loss_ledger_triggers: Vec<String>,
    pub hop_routes: Vec<String>,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

struct ChainState {
    erased: Vec<String>,
    triggers: Vec<String>,
    routes: Vec<String>,
}

impl ChainState {
    fn fail(&self, local: &str, canonical: &str, obstruction: &str, reason: String) -> CodaMurTransportStageReceipt {
        let mut routes = self.routes.clone();
        routes.push(local.to_string());
        CodaMurTransportStageReceipt {
            local_route: local.to_string(),
            canonical_terminal: canonical.to_string(),
            obstruction_class: obstruction.to_string(),
            commutation_verified: false,
            composed_erased_attributes: self.erased.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect(),
            loss_ledger_triggers: self.triggers.clone(),
            hop_routes: routes,
            certified: false,
            authorized: false,
            authority_effect: "None".to_string(),
            reason: Some(reason),
        }
    }
}

fn project_rows(rows: &[Row], heading: &[String]) -> Vec<Row> {
    rows.iter().map(|r| heading.iter().map(|a| (a.clone(), get_or_null(r, a).clone())).collect::<Map<_, _>>()).collect()
}

/// Hop 3: transport the initial and updated rows through each hop and check,
/// per hop, the target verifier, the loss ledger of erased attributes, and the
/// descent square D_target(F(r)) == F_bar(D_source(r)) on the group totals.
pub fn evaluate_stage3_coda_mur_chain(
    initial_rows: &[Row],
    updated_rows: &[Row],
    bqnf_initial_totals: &GroupTotals,
    bqnf_updated_totals: &GroupTotals,
    hops: &[CodaMurHopSpec],
) -> Result<CodaMurTransportStageReceipt, PyError> {
    let mut st = ChainState { erased: Vec::new(), triggers: Vec::new(), routes: Vec::new() };
    if hops.is_empty() {
        let mut r = st.fail("Unsupported", "Unsupported", "[NonZero - EmptyTransportChain]", "No transport hops declared".into());
        r.hop_routes.clear();
        return Ok(r);
    }
    let mut cur_init: Vec<Row> = initial_rows.to_vec();
    let mut cur_upd: Vec<Row> = updated_rows.to_vec();
    let piped = |k: &PyKey| matches!(k, PyKey::Str(s) if s.contains('|'));
    let use_str_keys = bqnf_initial_totals.keys().any(piped) || bqnf_updated_totals.keys().any(piped);

    for hop in hops {
        let name = &hop.hop_id;
        let Some(Value::Object(tv)) = &hop.target_verifier else {
            let reason = format!("Hop '{name}' missing authenticated target verifier dictionary");
            return Ok(st.fail("AuthorityLaundering", "Refuse", "[NonZero - MissingOrInvalidVerifier]", reason));
        };
        if tv.get("executed") != Some(&Value::Bool(true)) || tv.get("outcome").and_then(Value::as_str) != Some("verified") {
            let reason = format!("Hop '{name}' target verifier not executed or outcome != verified");
            return Ok(st.fail("AuthorityLaundering", "Refuse", "[NonZero - UnexecutedTargetVerifier]", reason));
        }
        let src: BTreeSet<&String> = hop.source_heading.iter().collect();
        let tgt: BTreeSet<&String> = hop.target_heading.iter().collect();
        let erased: Vec<String> = src.difference(&tgt).map(|s| (*s).clone()).collect();
        let invented: Vec<String> = tgt.difference(&src).map(|s| (*s).clone()).collect();
        if !invented.is_empty() {
            let reason = format!("Hop '{name}' target heading invents unmapped attributes: {}", list_repr_str(&invented));
            return Ok(st.fail("TransportViolation", "Reject", "[NonZero - UndeclaredTargetAttribute]", reason));
        }

        if !erased.is_empty() {
            let Some(Value::Object(ledger)) = &hop.loss_ledger else {
                let reason = format!("Hop '{name}' erases {} without a LossLedger", list_repr_str(&erased));
                return Ok(st.fail("LossLedgerMissing", "Refuse", "[NonZero - MissingLossLedger]", reason));
            };
            let mut declared: BTreeSet<PyKey> = BTreeSet::new();
            if let Some(v) = ledger.get("erased_attributes").filter(|v| crate::cochain::pyval::truthy(v)) {
                for item in py_iter(v)? {
                    declared.insert(py_key(&item)?);
                }
            }
            let undeclared: Vec<String> =
                erased.iter().filter(|e| !declared.contains(&PyKey::Str((*e).clone()))).cloned().collect();
            if !undeclared.is_empty() {
                let reason =
                    format!("Hop '{name}' dropped {} without booking in LossLedger", list_repr_str(&undeclared));
                return Ok(st.fail("LossLedgerMissing", "Refuse", "[NonZero - UnrecordedFieldDrop]", reason));
            }
            let trigger = get_or_null(ledger, "trigger_id");
            if trigger.as_str() != Some(CODA_MUR_TRIGGER_ID) {
                let reason = format!(
                    "Hop '{name}' LossLedger must declare trigger_id '{CODA_MUR_TRIGGER_ID}', got '{}'",
                    py_str(trigger)
                );
                return Ok(st.fail("LossLedgerMissing", "Refuse", "[NonZero - InvalidLossLedgerTrigger]", reason));
            }
            let (ok_seal, seal_err) =
                verify_loss_ledger_integrity(&Value::Object(ledger.clone())).map_err(from_domain)?;
            if !ok_seal {
                let reason = format!("Hop '{name}' LossLedger seal invalid: {}", seal_err.unwrap_or_else(|| "None".into()));
                return Ok(st.fail("LossLedgerMissing", "Refuse", "[NonZero - TamperedLossLedger]", reason));
            }
            st.erased.extend(erased.iter().cloned());
            st.triggers.push(CODA_MUR_TRIGGER_ID.to_string());
        }

        let group_attrs: Vec<String> = hop.group_attributes.clone().unwrap_or_else(|| vec![hop.group_attribute.clone()]);
        let mut required: BTreeSet<String> = group_attrs.iter().cloned().collect();
        required.insert(hop.value_attribute.clone());
        if let Some(p) = hop.predicate_attribute.as_ref().filter(|p| !p.is_empty()) {
            required.insert(p.clone());
        }
        let missing: Vec<String> = required.iter().filter(|a| !tgt.contains(a)).cloned().collect();
        if !missing.is_empty() {
            let reason = format!(
                "Hop '{name}' erased protected boundary attributes required for update commutation: {}",
                list_repr_str(&missing)
            );
            return Ok(st.fail("TransportViolation", "Reject", "[NonZero - ErasedProtectedBoundarySkeleton]", reason));
        }

        cur_init = project_rows(&cur_init, &hop.target_heading);
        cur_upd = project_rows(&cur_upd, &hop.target_heading);
        let predicates = match (&hop.predicate_attribute, &hop.predicate_expected_value) {
            (Some(p), Some(v)) if !p.is_empty() => vec![format!("{p} = {v}")],
            _ => Vec::new(),
        };
        let boundary = BqnfBoundary {
            relations: vec!["TargetRep".to_string()],
            attributes: required.iter().cloned().collect(),
            predicates,
            groups: group_attrs.clone(),
            aggregates: vec![format!("SUM({})", hop.value_attribute)],
            retained_structure: Vec::new(),
        };
        let f_init = compute_boundary_group_totals(&cur_init, &boundary, use_str_keys)?;
        let all_g: BTreeSet<&PyKey> =
            f_init.keys().chain(bqnf_initial_totals.keys()).chain(bqnf_updated_totals.keys()).collect();
        let mut d_after_f = GroupTotals::new();
        for g in all_g {
            let delta = bqnf_updated_totals.get(g).copied().unwrap_or(0.0) - bqnf_initial_totals.get(g).copied().unwrap_or(0.0);
            let val = f_init.get(g).copied().unwrap_or(0.0) + delta + hop.injected_target_tamper_delta;
            if val.abs() > 1e-12 {
                d_after_f.insert(g.clone(), val);
            }
        }
        let f_bar = compute_boundary_group_totals(&cur_upd, &boundary, use_str_keys)?;
        let commutes = d_after_f.keys().chain(f_bar.keys()).all(|g| {
            (d_after_f.get(g).copied().unwrap_or(0.0) - f_bar.get(g).copied().unwrap_or(0.0)).abs() <= 1e-9
        });
        if !commutes {
            let reason =
                format!("Hop '{name}' violated descent commutation square chi_F: D_target(F(r)) != F_bar(D_source(r))");
            return Ok(st.fail("TransportViolation", "Reject", "[NonZero - CommutationSquareDivergence]", reason));
        }
        st.routes.push(if erased.is_empty() { "TransportOk" } else { "DegradedTransportWithLoss" }.to_string());
    }

    let has_loss = !st.erased.is_empty();
    Ok(CodaMurTransportStageReceipt {
        local_route: if has_loss { "DegradedTransportWithLoss" } else { "TransportOk" }.to_string(),
        canonical_terminal: if has_loss { "Quarantine" } else { "Preserve" }.to_string(),
        obstruction_class: "[0]".to_string(),
        commutation_verified: true,
        composed_erased_attributes: st.erased.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect(),
        loss_ledger_triggers: st.triggers,
        hop_routes: st.routes,
        certified: true,
        authorized: false,
        authority_effect: "None".to_string(),
        reason: None,
    })
}

/// Receipt of Hop 4 (observer-relative freshness over a poset chain, nf.epistemic.freshness).
#[derive(Clone, Debug, PartialEq)]
pub struct ObserverPosetStageReceipt {
    pub terminal_route: String,
    pub canonical_terminal: String,
    pub poset_chain_valid: bool,
    pub monotonicity_preserved: bool,
    pub observer_decisions: Vec<Value>,
    pub admitted_observers: Vec<String>,
    pub rejected_observers: Vec<String>,
    pub certified: bool,
    pub authorized: bool,
    pub certified_implies_authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

fn route_of(d: &Value) -> Option<&str> {
    d.get("terminal_route").and_then(Value::as_str)
}

/// Hop 4: check that O_1 <= O_2 <= ... <= O_m is a stringency chain, evaluate
/// freshness for every observer, and verify upward monotonicity of admission.
pub fn evaluate_stage4_observer_freshness_poset(
    packet: &Map<String, Value>,
    observer_poset: &[ObserverSpec],
) -> Result<ObserverPosetStageReceipt, PyError> {
    let receipt = |route: &str, canon: &str, chain: bool, mono: bool, decisions: Vec<Value>, adm: Vec<String>, rej: Vec<String>, cert: bool, reason: Option<String>| {
        ObserverPosetStageReceipt {
            terminal_route: route.to_string(),
            canonical_terminal: canon.to_string(),
            poset_chain_valid: chain,
            monotonicity_preserved: mono,
            observer_decisions: decisions,
            admitted_observers: adm,
            rejected_observers: rej,
            certified: cert,
            authorized: false,
            certified_implies_authorized: false,
            authority_effect: "None".to_string(),
            reason,
        }
    };
    if observer_poset.is_empty() {
        let reason = Some("Empty observer poset chain declared".to_string());
        return Ok(receipt("Refuse", "Refuse", false, false, vec![], vec![], vec![], false, reason));
    }
    for (idx, pair) in observer_poset.windows(2).enumerate() {
        let (a, b) = (&pair[0], &pair[1]);
        if !a.is_more_stringent_than(b) {
            let reason = format!(
                "Observer poset chain violated O_{idx} <= O_{}: {} (lag={}, scopes={}) is not more stringent than {} (lag={}, scopes={})",
                idx + 1,
                a.observer_id,
                a.max_lag_seconds,
                str_tuple_repr(&a.authorized_scopes),
                b.observer_id,
                b.max_lag_seconds,
                str_tuple_repr(&b.authorized_scopes)
            );
            return Ok(receipt("PosetOrderViolation", "Refuse", false, false, vec![], vec![], vec![], false, Some(reason)));
        }
    }
    let obs: Vec<Value> = observer_poset
        .iter()
        .map(|o| json!({"observer_id": o.observer_id, "max_lag_seconds": o.max_lag_seconds, "authorized_scopes": o.authorized_scopes}))
        .collect();
    let packet_v = Value::Object(packet.clone());
    let decisions = evaluate_freshness(&json!({"packet": packet_v, "observers": obs})).map_err(from_domain)?;
    let (mono_ok, violations) = verify_observer_lattice_monotonicity(&obs, &packet_v).map_err(from_domain)?;
    let id_of = |d: &Value| d.get("observer_id").map(py_str).unwrap_or_else(|| "None".into());
    let admitted: Vec<String> = decisions.iter().filter(|d| route_of(d) == Some("AuthorizedFresh")).map(id_of).collect();
    let rejected: Vec<String> = decisions.iter().filter(|d| route_of(d) != Some("AuthorizedFresh")).map(id_of).collect();

    if !mono_ok {
        return Ok(receipt("MonotonicityViolation", "Refuse", true, false, decisions, admitted, rejected, false, Some(violations.join("; "))));
    }
    for (route, canon) in [("Refuse", "Refuse"), ("ConservativeInvalidate", "ConservativeInvalidate")] {
        if let Some(first) = decisions.iter().find(|d| route_of(d) == Some(route)) {
            let reason = first.get("reason").map(py_str).unwrap_or_else(|| "None".into());
            return Ok(receipt(route, canon, true, mono_ok, decisions, admitted, rejected, false, Some(reason)));
        }
    }
    if admitted.len() == observer_poset.len() {
        return Ok(receipt("AuthorizedFresh", "Preserve", true, true, decisions, admitted, rejected, true, None));
    }
    if !admitted.is_empty() {
        return Ok(receipt("PartialPosetAdmissibility", "Preserve", true, true, decisions, admitted, rejected, true, None));
    }
    let reason = Some("Packet replica lag exceeded max_lag_seconds for every observer in the poset chain".to_string());
    Ok(receipt("RefreshRequired", "Invalidate", true, true, decisions, admitted, rejected, false, reason))
}

/// End-to-end receipt of Hop 1 (3NF/BCNF), Hop 2 (BQNF) and Hop 3 (CODA_MUR).
#[derive(Clone, Debug, PartialEq)]
pub struct MultiHopCompositionReceipt {
    pub stage1_relational: RelationalSynthesisStageReceipt,
    pub stage2_bqnf: Option<BqnfStreamStageReceipt>,
    pub stage3_coda_mur: Option<CodaMurTransportStageReceipt>,
    pub overall_terminal: String,
    pub end_to_end_commutes: bool,
    pub certified: bool,
    pub authorized: bool,
    pub certified_implies_authorized: bool,
    pub authority_effect: String,
}

/// The 3-stage pipeline: 3NF/BCNF synthesis, BQNF CDC stream, CODA_MUR transport.
pub fn run_multi_hop_pipeline(
    schema: &RelationalSchema,
    initial_rows: &[Row],
    boundary: &BqnfBoundary,
    cdc_events: &[BqnfCdcEvent],
    transport_hops: &[CodaMurHopSpec],
    pk_attribute: &str,
) -> Result<MultiHopCompositionReceipt, PyError> {
    let done = |s1: RelationalSynthesisStageReceipt, s2, s3, overall: String, ok: bool| MultiHopCompositionReceipt {
        stage1_relational: s1,
        stage2_bqnf: s2,
        stage3_coda_mur: s3,
        overall_terminal: overall,
        end_to_end_commutes: ok,
        certified: ok,
        authorized: false,
        certified_implies_authorized: false,
        authority_effect: "None".to_string(),
    };
    let (s1, rejoined_init) = evaluate_stage1_relational_synthesis(schema, initial_rows)?;
    if !s1.certified {
        let t = s1.canonical_terminal.clone();
        return Ok(done(s1, None, None, t, false));
    }
    let init_totals = compute_boundary_group_totals(&rejoined_init, boundary, false)?;
    let (s2, rejoined_upd) =
        evaluate_stage2_bqnf_stream(schema, &s1.nf3_component_sets(), &rejoined_init, boundary, cdc_events, pk_attribute)?;
    if !s2.certified {
        let t = s2.canonical_terminal.clone();
        return Ok(done(s1, Some(s2), None, t, false));
    }
    let s3 = evaluate_stage3_coda_mur_chain(&rejoined_init, &rejoined_upd, &init_totals, &s2.incremental_totals_by_group, transport_hops)?;
    if !s3.certified {
        let t = s3.canonical_terminal.clone();
        return Ok(done(s1, Some(s2), Some(s3), t, false));
    }
    let overall = if s3.canonical_terminal == "Quarantine" {
        "Quarantine"
    } else if s2.canonical_terminal == "Repair" {
        "Repair"
    } else {
        "Preserve"
    };
    Ok(done(s1, Some(s2), Some(s3), overall.to_string(), true))
}

/// End-to-end receipt of the 4-stage pipeline.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtendedMultiHopCompositionReceipt {
    pub stage1_relational: RelationalSynthesisStageReceipt,
    pub stage2_cochain: Option<CochainExtremaQuantileStageReceipt>,
    pub stage3_coda_mur: Option<CodaMurTransportStageReceipt>,
    pub stage4_observer_poset: Option<ObserverPosetStageReceipt>,
    pub overall_terminal: String,
    pub end_to_end_commutes: bool,
    pub certified: bool,
    pub authorized: bool,
    pub certified_implies_authorized: bool,
    pub authority_effect: String,
}

/// Initial composite-group totals of the rejoined instance (`float(r.get("amount", 0.0))` per group).
pub(crate) fn composite_amount_totals(rows: &[Row], group_attributes: &[String]) -> Result<GroupTotals, PyError> {
    let mut totals = GroupTotals::new();
    for r in rows {
        let key = PyKey::Str(encode_composite_group_key(r, group_attributes)?);
        let add = float_get_or_zero(r, "amount")?;
        *totals.entry(key).or_insert(0.0) += add;
    }
    Ok(totals)
}

/// Updated group totals read from the Hop 2b cache: groups with rows and a non-zero total.
pub(crate) fn cached_totals(cached_state: &std::collections::BTreeMap<String, GroupState>) -> GroupTotals {
    cached_state
        .iter()
        .filter(|(_, s)| s.count > 0 && s.total.abs() > 1e-12)
        .map(|(k, s)| (PyKey::Str(k.clone()), s.total))
        .collect()
}

/// The 4-stage pipeline: 3NF/BCNF synthesis, extremum and quantile cochains,
/// CODA_MUR transport, observer freshness poset.
pub fn run_extended_multi_hop_pipeline(
    schema: &RelationalSchema,
    initial_rows: &[Row],
    cochain_cdc_events: &[SalesCochainCdcSpec],
    transport_hops: &[CodaMurHopSpec],
    observer_poset: &[ObserverSpec],
    freshness_packet: &Map<String, Value>,
    options: &CochainOptions,
) -> Result<ExtendedMultiHopCompositionReceipt, PyError> {
    let done = |s1: RelationalSynthesisStageReceipt, s2, s3, s4, overall: String, ok: bool| ExtendedMultiHopCompositionReceipt {
        stage1_relational: s1,
        stage2_cochain: s2,
        stage3_coda_mur: s3,
        stage4_observer_poset: s4,
        overall_terminal: overall,
        end_to_end_commutes: ok,
        certified: ok,
        authorized: false,
        certified_implies_authorized: false,
        authority_effect: "None".to_string(),
    };
    let (s1, rejoined_init) = evaluate_stage1_relational_synthesis(schema, initial_rows)?;
    if !s1.certified {
        let t = s1.canonical_terminal.clone();
        return Ok(done(s1, None, None, None, t, false));
    }
    let (s2, rejoined_upd) =
        evaluate_stage2b_cochain_extrema_quantiles(schema, &s1.nf3_component_sets(), &rejoined_init, cochain_cdc_events, options)?;
    if !s2.certified {
        let t = s2.canonical_terminal.clone();
        return Ok(done(s1, Some(s2), None, None, t, false));
    }
    let init_totals = composite_amount_totals(&rejoined_init, &options.group_attributes)?;
    let upd_totals = cached_totals(&s2.cached_state);
    let s3 = evaluate_stage3_coda_mur_chain(&rejoined_init, &rejoined_upd, &init_totals, &upd_totals, transport_hops)?;
    if !s3.certified {
        let t = s3.canonical_terminal.clone();
        return Ok(done(s1, Some(s2), Some(s3), None, t, false));
    }
    let s4 = evaluate_stage4_observer_freshness_poset(freshness_packet, observer_poset)?;
    if !s4.certified {
        let t = s4.canonical_terminal.clone();
        return Ok(done(s1, Some(s2), Some(s3), Some(s4), t, false));
    }
    let overall = if s3.canonical_terminal == "Quarantine" {
        "Quarantine"
    } else if s2.canonical_terminal == "Recompute" {
        "Recompute"
    } else if s2.canonical_terminal == "Repair" {
        "Repair"
    } else {
        "Preserve"
    };
    Ok(done(s1, Some(s2), Some(s3), Some(s4), overall.to_string(), true))
}
