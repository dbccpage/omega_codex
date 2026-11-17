//! Watermarked out-of-order CDC streams coupled to the observer freshness poset.
//!
//! Ports `WatermarkSpec`, `WatermarkedStepReceipt`, `WatermarkedStreamReceipt`,
//! `_snapshot_quantile_cochain` and
//! `evaluate_watermarked_cdc_stream_with_observer_poset` from
//! `normal_forms/multi_hop_composition.py`. Late events may rewrite historical
//! quantile buckets and shift the replica lag each observer sees; the stream
//! is certified when the cochain caches agree with the 3NF rejoin, admission is
//! anti-monotone in lag, and the result equals the event-time ordered replay.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{json, Map, Value};

use crate::cochain::evaluator::NormalFormsEvaluator;
use crate::cochain::pyval::{float_repr, py_strip, str_list_repr, PyError};
use crate::cochain::sales_cochain::SalesCdcEvent;
use crate::cochain::store::NormalFormsStore;
use crate::domain::reconciliation::ObserverSpec;
use crate::domain::relational::RelationalSchema;

use super::ledger::Row;
use super::pyhelp::{float_item, float_value, int_item, py_max, py_round, str_tuple_repr};
use super::relational_hop::{check_instance_satisfies_fds, encode_composite_group_key, evaluate_stage1_relational_synthesis};
use super::stream_hops::{
    active_bucket_counts, evaluate_stage2b_cochain_extrema_quantiles, resolve_group_keys, sales_event,
    CochainExtremaQuantileStageReceipt, CochainOptions, SalesCochainCdcSpec,
};
use super::transport_hops::{
    cached_totals, composite_amount_totals, evaluate_stage3_coda_mur_chain, evaluate_stage4_observer_freshness_poset,
    CodaMurHopSpec, CodaMurTransportStageReceipt, ObserverPosetStageReceipt,
};

/// Event-time watermark policy for late-arriving CDC streams.
#[derive(Clone, Debug, PartialEq)]
pub struct WatermarkSpec {
    pub allowed_lateness_seconds: f64,
    pub initial_watermark_seconds: f64,
    pub base_replica_lag_seconds: f64,
    pub packet_scope: String,
    pub reject_beyond_watermark: bool,
}

impl WatermarkSpec {
    /// A policy with the given lateness and the Python defaults for the rest.
    pub fn new(allowed_lateness_seconds: f64) -> Self {
        WatermarkSpec {
            allowed_lateness_seconds,
            initial_watermark_seconds: 0.0,
            base_replica_lag_seconds: 0.0,
            packet_scope: "regional_sales".to_string(),
            reject_beyond_watermark: true,
        }
    }
}

/// Per-step receipt of a watermarked stream.
#[derive(Clone, Debug, PartialEq)]
pub struct WatermarkedStepReceipt {
    pub step_index: usize,
    pub sale_id: i64,
    pub op_type: String,
    pub event_timestamp: f64,
    pub ingestion_timestamp: f64,
    pub max_event_timestamp: f64,
    pub watermark_timestamp: f64,
    pub is_out_of_order: bool,
    pub event_lateness_seconds: f64,
    pub effective_replica_lag_seconds: f64,
    pub within_watermark: bool,
    pub cochain_step_terminal: String,
    pub bucket_splits_at_step: i64,
    pub bucket_merges_at_step: i64,
    pub active_bucket_counts: BTreeMap<String, i64>,
    pub cached_medians: BTreeMap<String, Option<f64>>,
    pub true_medians: BTreeMap<String, Option<f64>>,
    pub observer_poset_terminal: String,
    pub admitted_observers: Vec<String>,
    pub rejected_observers: Vec<String>,
    pub poset_monotonicity_preserved: bool,
}

/// Receipt of [`evaluate_watermarked_cdc_stream_with_observer_poset`].
#[derive(Clone, Debug, PartialEq)]
pub struct WatermarkedStreamReceipt {
    pub terminal_route: String,
    pub canonical_terminal: String,
    pub events_submitted: usize,
    pub events_applied: usize,
    pub out_of_order_events_applied: i64,
    pub late_events_rejected_or_quarantined: i64,
    pub historical_bucket_mutations_on_late_events: i64,
    pub total_bucket_splits: i64,
    pub total_bucket_merges: i64,
    pub final_watermark_timestamp: f64,
    pub max_event_timestamp: f64,
    pub max_observed_replica_lag_seconds: f64,
    pub poset_threshold_shifts: i64,
    pub lag_anti_monotonicity_verified: bool,
    pub all_step_posets_monotonic: bool,
    pub converges_to_event_time_order: bool,
    pub step_receipts: Vec<WatermarkedStepReceipt>,
    pub final_cochain_receipt: Option<CochainExtremaQuantileStageReceipt>,
    pub final_observer_poset_receipt: Option<ObserverPosetStageReceipt>,
    pub coda_mur_receipt: Option<CodaMurTransportStageReceipt>,
    pub certified: bool,
    pub authorized: bool,
    pub certified_implies_authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

/// Active `(lower_bound, upper_bound, count)` buckets per region, bounds rounded to 9 places,
/// ordered by region, lower bound and bucket number.
pub fn snapshot_quantile_cochain(store: &NormalFormsStore) -> BTreeMap<String, Vec<(f64, f64, i64)>> {
    let regions: BTreeSet<&String> = store.region_quantile_cochain.iter().map(|b| &b.region).collect();
    let mut snap = BTreeMap::new();
    for reg in regions {
        let rows: Vec<(f64, f64, i64)> = store
            .ordered_buckets(reg, true)
            .iter()
            .map(|b| (py_round(b.lower_bound, 9), py_round(b.upper_bound, 9), b.count))
            .collect();
        if !rows.is_empty() {
            snap.insert(reg.clone(), rows);
        }
    }
    snap
}

/// Counters and clocks of a stream in progress; every receipt copies them.
struct StreamState {
    submitted: usize,
    applied: Vec<SalesCochainCdcSpec>,
    ooo_applied: i64,
    late: i64,
    historical: i64,
    splits: i64,
    merges: i64,
    watermark: f64,
    max_event: f64,
    max_lag: f64,
    shifts: i64,
    all_mono: bool,
    steps: Vec<WatermarkedStepReceipt>,
}

impl StreamState {
    fn receipt(
        &self,
        route: &str,
        canonical: &str,
        all_mono: bool,
        observer: Option<ObserverPosetStageReceipt>,
        reason: Option<String>,
    ) -> WatermarkedStreamReceipt {
        WatermarkedStreamReceipt {
            terminal_route: route.to_string(),
            canonical_terminal: canonical.to_string(),
            events_submitted: self.submitted,
            events_applied: self.applied.len(),
            out_of_order_events_applied: self.ooo_applied,
            late_events_rejected_or_quarantined: self.late,
            historical_bucket_mutations_on_late_events: self.historical,
            total_bucket_splits: self.splits,
            total_bucket_merges: self.merges,
            final_watermark_timestamp: self.watermark,
            max_event_timestamp: self.max_event,
            max_observed_replica_lag_seconds: self.max_lag,
            poset_threshold_shifts: self.shifts,
            lag_anti_monotonicity_verified: false,
            all_step_posets_monotonic: all_mono,
            converges_to_event_time_order: false,
            step_receipts: self.steps.clone(),
            final_cochain_receipt: None,
            final_observer_poset_receipt: observer,
            coda_mur_receipt: None,
            certified: false,
            authorized: false,
            certified_implies_authorized: false,
            authority_effect: "None".to_string(),
            reason,
        }
    }
}

fn packet(value_ref: String, scope: &str, lag: f64) -> Map<String, Value> {
    match json!({"value_ref": value_ref, "packet_scope": scope, "replica_lag_seconds": float_value(lag)}) {
        Value::Object(m) => m,
        _ => Map::new(),
    }
}

/// Evaluate an out-of-order, late-arriving watermarked CDC stream whose delayed
/// events mutate historical quantile buckets and shift observer freshness lag.
///
/// `transport_hops`, when given, adds a CODA_MUR transport check of the final state.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_watermarked_cdc_stream_with_observer_poset(
    schema: &RelationalSchema,
    initial_rows: &[Row],
    cochain_cdc_events: &[SalesCochainCdcSpec],
    watermark_spec: &WatermarkSpec,
    observer_poset: &[ObserverSpec],
    transport_hops: Option<&[CodaMurHopSpec]>,
    options: &CochainOptions,
) -> Result<WatermarkedStreamReceipt, PyError> {
    let grp = &options.group_attributes;
    let pk = options.pk_attribute.as_str();
    let wm = watermark_spec;
    let mut st = StreamState {
        submitted: cochain_cdc_events.len(),
        applied: Vec::new(),
        ooo_applied: 0,
        late: 0,
        historical: 0,
        splits: 0,
        merges: 0,
        watermark: 0.0,
        max_event: 0.0,
        max_lag: 0.0,
        shifts: 0,
        all_mono: true,
        steps: Vec::new(),
    };

    if wm.allowed_lateness_seconds < 0.0
        || wm.initial_watermark_seconds < 0.0
        || wm.base_replica_lag_seconds < 0.0
        || py_strip(&wm.packet_scope).is_empty()
    {
        let reason = "Invalid WatermarkSpec parameters (negative lateness/watermark/lag or empty packet_scope)";
        return Ok(st.receipt("Refuse", "Refuse", false, None, Some(reason.to_string())));
    }
    st.watermark = wm.initial_watermark_seconds;
    st.max_event = wm.initial_watermark_seconds;
    if grp.is_empty() || grp.iter().any(|g| !schema.attributes.contains(g)) {
        let reason = format!("Invalid or undeclared group_attributes: {}", str_tuple_repr(grp));
        return Ok(st.receipt("Refuse", "Refuse", false, None, Some(reason)));
    }
    let (s1, rejoined_init) = evaluate_stage1_relational_synthesis(schema, initial_rows)?;
    if !s1.certified {
        return Ok(st.receipt(&s1.terminal_route, &s1.canonical_terminal, false, None, s1.reason.clone()));
    }
    let init_poset = evaluate_stage4_observer_freshness_poset(
        &packet("watermark_stream:init".to_string(), &wm.packet_scope, wm.base_replica_lag_seconds),
        observer_poset,
    )?;
    if !init_poset.poset_chain_valid || matches!(init_poset.canonical_terminal.as_str(), "Refuse" | "ConservativeInvalidate") {
        st.max_lag = wm.base_replica_lag_seconds;
        let (route, canon, reason) =
            (init_poset.terminal_route.clone(), init_poset.canonical_terminal.clone(), init_poset.reason.clone());
        return Ok(st.receipt(&route, &canon, false, Some(init_poset), reason));
    }

    let mut current: Vec<Row> = rejoined_init.clone();
    st.max_lag = wm.base_replica_lag_seconds;
    let mut prev_ingest: Option<f64> = None;
    let mut prev_admitted: Option<Vec<String>> = None;
    let mut last_s4 = init_poset;
    let cdc = options.cdc_options();
    let repair = options.repair_options();

    let mut evaluator = NormalFormsEvaluator::new();
    for row in &current {
        let key = encode_composite_group_key(row, grp)?;
        let ev = SalesCdcEvent::insert(int_item(row, pk)?, &key, float_item(row, "amount")?);
        let reb = evaluator.apply_sales_cdc(&ev, &cdc)?;
        st.splits += reb.splits_executed;
        st.merges += reb.merges_executed;
    }
    evaluator.process_bqnf_incremental_repair(&repair)?;

    for (i, ev) in cochain_cdc_events.iter().enumerate() {
        let idx = i + 1;
        let (t_event, t_ingest) = match (ev.event_timestamp, ev.ingestion_timestamp) {
            (Some(e), Some(g)) if !(e < 0.0) && !(g < 0.0) => (e, g),
            _ => {
                let reason = format!("Step {idx}: missing or negative event_timestamp or ingestion_timestamp");
                return Ok(st.receipt("ConservativeInvalidate", "ConservativeInvalidate", false, Some(last_s4), Some(reason)));
            }
        };
        if let Some(prev) = prev_ingest {
            if t_ingest < prev - 1e-9 {
                let reason = format!(
                    "Step {idx}: non-monotonic physical ingestion timestamp ({} < previous {})",
                    float_repr(t_ingest),
                    float_repr(prev)
                );
                return Ok(st.receipt("OutOfOrderIngestionClock", "Invalidate", false, Some(last_s4), Some(reason)));
            }
        }
        prev_ingest = Some(t_ingest);
        if t_ingest < t_event - 1e-9 {
            let reason = format!(
                "Step {idx}: ingestion_timestamp ({}) precedes event_timestamp ({})",
                float_repr(t_ingest),
                float_repr(t_event)
            );
            return Ok(st.receipt("NegativeEventLagViolation", "ConservativeInvalidate", false, Some(last_s4), Some(reason)));
        }

        let is_ooo = idx > 1 && t_event < st.max_event - 1e-9;
        let lateness = if idx > 1 { py_max(&[0.0, st.max_event - t_event]) } else { 0.0 };
        st.max_event = py_max(&[st.max_event, t_event]);
        st.watermark = py_max(&[st.watermark, st.max_event - wm.allowed_lateness_seconds]);
        let within = t_event >= st.watermark - 1e-9;
        let lag = py_max(&[wm.base_replica_lag_seconds, t_ingest - t_event, lateness]);
        st.max_lag = py_max(&[st.max_lag, lag]);

        let s4 = evaluate_stage4_observer_freshness_poset(
            &packet(format!("watermark_stream:step_{idx}:sale_{}", ev.sale_id), &wm.packet_scope, lag),
            observer_poset,
        )?;
        last_s4 = s4.clone();
        st.all_mono = st.all_mono && s4.monotonicity_preserved;
        if prev_admitted.as_ref().is_some_and(|p| *p != s4.admitted_observers) {
            st.shifts += 1;
        }
        prev_admitted = Some(s4.admitted_observers.clone());

        let (step_max_event, step_watermark) = (st.max_event, st.watermark);
        let (s4_route, s4_admitted, s4_rejected, s4_mono) = (
            s4.terminal_route.clone(),
            s4.admitted_observers.clone(),
            s4.rejected_observers.clone(),
            s4.monotonicity_preserved,
        );
        let step_receipt = |terminal: String,
                            within: bool,
                            splits: i64,
                            merges: i64,
                            counts: BTreeMap<String, i64>,
                            cached: BTreeMap<String, Option<f64>>,
                            truth: BTreeMap<String, Option<f64>>| {
            WatermarkedStepReceipt {
                step_index: idx,
                sale_id: ev.sale_id,
                op_type: ev.op_type.clone(),
                event_timestamp: t_event,
                ingestion_timestamp: t_ingest,
                max_event_timestamp: step_max_event,
                watermark_timestamp: step_watermark,
                is_out_of_order: is_ooo,
                event_lateness_seconds: lateness,
                effective_replica_lag_seconds: lag,
                within_watermark: within,
                cochain_step_terminal: terminal,
                bucket_splits_at_step: splits,
                bucket_merges_at_step: merges,
                active_bucket_counts: counts,
                cached_medians: cached,
                true_medians: truth,
                observer_poset_terminal: s4_route.clone(),
                admitted_observers: s4_admitted.clone(),
                rejected_observers: s4_rejected.clone(),
                poset_monotonicity_preserved: s4_mono,
            }
        };

        if !within {
            st.late += 1;
            if wm.reject_beyond_watermark {
                let reason = format!(
                    "Step {idx}: late event (t_event={}) fell below advancing watermark (W={}, allowed_lateness={})",
                    float_repr(t_event),
                    float_repr(st.watermark),
                    float_repr(wm.allowed_lateness_seconds)
                );
                return Ok(st.receipt("LateEventExceedsWatermark", "Invalidate", st.all_mono, Some(s4), Some(reason)));
            }
            let counts = active_bucket_counts(evaluator.store());
            let r = step_receipt("QuarantinedLateEvent".to_string(), false, 0, 0, counts, BTreeMap::new(), BTreeMap::new());
            st.steps.push(r);
            continue;
        }

        let mut active: BTreeSet<i64> = BTreeSet::new();
        for r in &current {
            active.insert(int_item(r, pk)?);
        }
        if ev.op_type == "INSERT" && active.contains(&ev.sale_id) {
            let reason = format!("Step {idx}: duplicate INSERT for already-active {pk}={}", ev.sale_id);
            return Ok(st.receipt("CausalKeyViolation", "Invalidate", st.all_mono, Some(s4), Some(reason)));
        }
        if matches!(ev.op_type.as_str(), "DELETE" | "UPDATE") && !active.contains(&ev.sale_id) {
            let reason =
                format!("Step {idx}: out-of-order {} arrived before INSERT for {pk}={}", ev.op_type, ev.sale_id);
            return Ok(st.receipt("CausalKeyViolation", "Invalidate", st.all_mono, Some(s4), Some(reason)));
        }

        let (old_key, new_key) = resolve_group_keys(ev, &current, grp, pk)?;
        let invalid = |st: &StreamState, s4: ObserverPosetStageReceipt, route: &str, reason: String| {
            st.receipt(route, if route == "Unsupported" { "Unsupported" } else { "Invalidate" }, st.all_mono, Some(s4), Some(reason))
        };
        let candidate: Vec<Row> = match ev.op_type.as_str() {
            "INSERT" => {
                let Some(new_row) = ev.new_row.as_ref().filter(|_| new_key.is_some() && ev.new_amount.is_some()) else {
                    let reason = format!("Step {idx}: INSERT missing new_g_key, new_amount, or new_row");
                    return Ok(invalid(&st, s4, "Invalidate", reason));
                };
                let mut c = current.clone();
                c.push(new_row.clone());
                c
            }
            "DELETE" => {
                if old_key.is_none() || ev.old_amount.is_none() {
                    let reason = format!("Step {idx}: DELETE missing old_g_key or old_amount");
                    return Ok(invalid(&st, s4, "Invalidate", reason));
                }
                let mut c = Vec::new();
                for r in &current {
                    if int_item(r, pk)? != ev.sale_id {
                        c.push(r.clone());
                    }
                }
                c
            }
            "UPDATE" => {
                let complete = old_key.is_some() && ev.old_amount.is_some() && new_key.is_some() && ev.new_amount.is_some();
                let Some(new_row) = ev.new_row.as_ref().filter(|_| complete) else {
                    let reason = format!("Step {idx}: UPDATE missing old/new group key, amount, or new_row");
                    return Ok(invalid(&st, s4, "Invalidate", reason));
                };
                let mut c = Vec::new();
                for r in &current {
                    c.push(if int_item(r, pk)? == ev.sale_id { new_row.clone() } else { r.clone() });
                }
                c
            }
            other => {
                let reason = format!("Step {idx}: unsupported CDC op_type '{other}'");
                return Ok(invalid(&st, s4, "Unsupported", reason));
            }
        };
        let (fd_ok, fd_err) = check_instance_satisfies_fds(&candidate, &schema.dependencies);
        if !fd_ok {
            let reason = format!("Step {idx}: FD violation on out-of-order CDC mutation: {}", fd_err.unwrap_or_default());
            return Ok(st.receipt("ClosureFailure", "ClosureFailure", st.all_mono, Some(s4), Some(reason)));
        }

        let pre = snapshot_quantile_cochain(evaluator.store());
        current = candidate;
        st.applied.push(ev.clone());
        if is_ooo {
            st.ooo_applied += 1;
        }
        let reb = evaluator.apply_sales_cdc(&sales_event(ev, old_key, new_key), &cdc)?;
        st.splits += reb.splits_executed;
        st.merges += reb.merges_executed;
        let audit = evaluator.process_bqnf_incremental_repair(&repair)?;
        let post = snapshot_quantile_cochain(evaluator.store());
        if is_ooo && post != pre {
            st.historical += 1;
        }
        if options.use_cochain {
            let (q_ok, q_errs) = evaluator.verify_quantile_cochain_invariants(None);
            if !q_ok {
                let reason = format!("Step {idx}: quantile cochain invariant violation: {}", str_list_repr(&q_errs));
                return Ok(st.receipt("ClosureFailure", "ClosureFailure", st.all_mono, Some(s4), Some(reason)));
            }
        }
        let truth: BTreeMap<String, Option<f64>> =
            post.keys().map(|k| (k.clone(), evaluator.compute_true_median(k))).collect();
        let counts: BTreeMap<String, i64> = post.iter().map(|(k, b)| (k.clone(), b.len() as i64)).collect();
        let r = step_receipt(
            audit.terminal.clone(),
            true,
            reb.splits_executed,
            reb.merges_executed,
            counts,
            audit.cached_medians.clone(),
            truth,
        );
        st.steps.push(r);
    }

    let nf3 = s1.nf3_component_sets();
    let (final_s2b, rejoined_upd) =
        evaluate_stage2b_cochain_extrema_quantiles(schema, &nf3, &rejoined_init, &st.applied, options)?;

    let mut anti_mono = true;
    let ids: Vec<String> = observer_poset.iter().map(|o| o.observer_id.clone()).collect();
    for sr in &st.steps {
        let n = sr.admitted_observers.len();
        let expected: &[String] = if n > 0 { &ids[ids.len().saturating_sub(n)..] } else { &[] };
        if sr.admitted_observers.as_slice() != expected {
            anti_mono = false;
            break;
        }
    }
    if anti_mono {
        for i in 0..st.steps.len() {
            for j in 0..st.steps.len() {
                if st.steps[i].effective_replica_lag_seconds <= st.steps[j].effective_replica_lag_seconds + 1e-9 {
                    let ai: BTreeSet<&String> = st.steps[i].admitted_observers.iter().collect();
                    if !st.steps[j].admitted_observers.iter().all(|o| ai.contains(o)) {
                        anti_mono = false;
                        break;
                    }
                }
            }
        }
    }

    let mut order: Vec<(usize, &SalesCochainCdcSpec)> = st.applied.iter().enumerate().collect();
    let ts = |e: &SalesCochainCdcSpec| e.event_timestamp.unwrap_or(0.0);
    order.sort_by(|a, b| ts(a.1).partial_cmp(&ts(b.1)).unwrap_or(std::cmp::Ordering::Equal).then(a.0.cmp(&b.0)));
    let sorted_events: Vec<SalesCochainCdcSpec> = order.into_iter().map(|(_, e)| e.clone()).collect();
    let (et_s2b, _) = evaluate_stage2b_cochain_extrema_quantiles(schema, &nf3, &rejoined_init, &sorted_events, options)?;
    let converges = final_s2b.certified && et_s2b.certified && converges_to(&final_s2b, &et_s2b)?;

    let mut s3: Option<CodaMurTransportStageReceipt> = None;
    if let Some(hops) = transport_hops {
        let init_totals = composite_amount_totals(&rejoined_init, grp)?;
        let upd_totals = cached_totals(&final_s2b.cached_state);
        let r3 = evaluate_stage3_coda_mur_chain(&rejoined_init, &rejoined_upd, &init_totals, &upd_totals, hops)?;
        if !r3.certified {
            let mut out = st.receipt(&r3.local_route, &r3.canonical_terminal, st.all_mono, Some(last_s4), r3.reason.clone());
            out.lag_anti_monotonicity_verified = anti_mono;
            out.converges_to_event_time_order = converges;
            out.final_cochain_receipt = Some(final_s2b);
            out.coda_mur_receipt = Some(r3);
            return Ok(out);
        }
        s3 = Some(r3);
    }

    let certified = final_s2b.certified && anti_mono && st.all_mono && converges && s3.as_ref().map_or(true, |r| r.certified);
    let s3_quarantine = s3.as_ref().is_some_and(|r| r.canonical_terminal == "Quarantine");
    let (route, canon) = if !certified {
        ("ClosureFailure".to_string(), "ClosureFailure")
    } else if st.late > 0 || s3_quarantine {
        (if st.late > 0 { "WatermarkedQuarantine".to_string() } else { final_s2b.terminal_route.clone() }, "Quarantine")
    } else if final_s2b.canonical_terminal == "Recompute" {
        ("Recompute".to_string(), "Recompute")
    } else {
        ("Repair".to_string(), "Repair")
    };
    let reason = if certified { None } else { Some("Watermarked stream failed convergence or monotonicity checks".to_string()) };
    let mut out = st.receipt(&route, canon, st.all_mono, Some(last_s4), reason);
    out.lag_anti_monotonicity_verified = anti_mono;
    out.converges_to_event_time_order = converges;
    out.final_cochain_receipt = Some(final_s2b);
    out.coda_mur_receipt = s3;
    out.certified = certified;
    Ok(out)
}

/// Do the arrival-order and event-time-order replays agree on every cached group?
fn converges_to(a: &CochainExtremaQuantileStageReceipt, b: &CochainExtremaQuantileStageReceipt) -> Result<bool, PyError> {
    if a.cached_state.keys().ne(b.cached_state.keys()) {
        return Ok(false);
    }
    let missing = |k: &str| PyError::new(crate::cochain::pyval::PyErrorKind::KeyError, crate::cochain::pyval::str_repr(k));
    let mut ok = true;
    for (k, sa) in &a.cached_state {
        let sb = &b.cached_state[k];
        if sa.count != sb.count || (sa.total - sb.total).abs() > 1e-7 {
            ok = false;
        }
        let ea = a.cached_extrema.get(k).ok_or_else(|| missing(k))?;
        let eb = b.cached_extrema.get(k).ok_or_else(|| missing(k))?;
        if ea.min.is_none() != eb.min.is_none() || ea.max.is_none() != eb.max.is_none() {
            ok = false;
        } else if let (Some(amin), Some(bmin)) = (ea.min, eb.min) {
            let far = |x: Option<f64>, y: Option<f64>| match (x, y) {
                (Some(x), Some(y)) => (x - y).abs() > 1e-7,
                _ => false,
            };
            if (amin - bmin).abs() > 1e-7 || far(ea.max, eb.max) {
                ok = false;
            }
        }
        let ta = a.true_medians.get(k).copied().flatten();
        let tb = b.true_medians.get(k).copied().flatten();
        match (ta, tb) {
            (None, None) => {}
            (Some(x), Some(y)) => {
                if (x - y).abs() > 1e-7 {
                    ok = false;
                }
            }
            _ => ok = false,
        }
    }
    Ok(ok)
}
