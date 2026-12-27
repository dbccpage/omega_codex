use crate::report_grounded_ranking::{rank_trace, ReportCollision, ReportOrder};
use num_bigint::BigUint;
use num_rational::BigRational;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;
use std::num::NonZeroUsize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Warmup {
    /// Match the archived predicate by clipping negative source ticks to zero.
    ClipToZero,
    /// Begin comparing only when the full window is available.
    SkipIncomplete,
}

impl Warmup {
    /// Compute a comparison's source tick when the policy includes it.
    pub fn source_tick(self, tick: usize, lag: usize) -> Option<usize> {
        match self {
            Self::ClipToZero => Some(tick.saturating_sub(lag)),
            Self::SkipIncomplete => tick.checked_sub(lag),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyncWarmup {
    Compare(Warmup),
    RequireDelivery,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyncEndpoints {
    Skipped,
    Agree,
    Mismatch { stream: usize, source_tick: usize },
    Undefined,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SyncStop {
    pub destination_tick: usize,
    pub improves: bool,
    pub endpoints: SyncEndpoints,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyncTraceError {
    UnknownReport { tick: usize },
    WidthChanged { tick: usize },
}

/// Replay the strict-order and uniform-lag checks with every stream covered.
/// All full-window views are delivered. Before the first full window, the
/// warm-up policy can skip, clip to tick zero, or require an unavailable packet.
/// Stops are indexed by destination tick. A prefix can end before any stop.
pub fn first_uniform_sync_stop<R: Eq + Hash>(
    order: &ReportOrder<'_, Vec<R>>,
    reports: &[Vec<R>],
    lag: NonZeroUsize,
    warmup: SyncWarmup,
) -> Result<Option<SyncStop>, SyncTraceError> {
    let Some(initial) = reports.first() else {
        return Ok(None);
    };
    order
        .dominates(initial, initial)
        .ok_or(SyncTraceError::UnknownReport { tick: 0 })?;
    for (tick, report) in reports.iter().enumerate().skip(1) {
        if report.len() != initial.len() {
            return Err(SyncTraceError::WidthChanged { tick });
        }
        let improves = order
            .dominates(report, &reports[tick - 1])
            .ok_or(SyncTraceError::UnknownReport { tick })?;
        let source = match warmup {
            SyncWarmup::Compare(policy) => policy.source_tick(tick, lag.get()),
            SyncWarmup::RequireDelivery => tick.checked_sub(lag.get()),
        };
        let endpoints = match source {
            Some(source_tick) => reports[source_tick]
                .iter()
                .zip(report)
                .position(|(old, live)| old != live)
                .map_or(SyncEndpoints::Agree, |stream| SyncEndpoints::Mismatch {
                    stream,
                    source_tick,
                }),
            None if warmup == SyncWarmup::RequireDelivery => SyncEndpoints::Undefined,
            None => SyncEndpoints::Skipped,
        };
        if !improves
            || matches!(
                endpoints,
                SyncEndpoints::Mismatch { .. } | SyncEndpoints::Undefined
            )
        {
            return Ok(Some(SyncStop {
                destination_tick: tick,
                improves,
                endpoints,
            }));
        }
    }
    Ok(None)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Probe {
    pub sender: usize,
    pub receiver: usize,
    pub lag: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndpointError {
    UnknownSite { probe: usize },
    MissingReport { probe: usize, tick: usize },
    FutureSource { probe: usize, source_tick: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EndpointMismatch {
    pub probe: usize,
    pub source_tick: usize,
}

fn probe_series<'a, R>(
    reports: &[&'a [R]],
    sender: usize,
    receiver: usize,
    probe: usize,
) -> Result<&'a [R], EndpointError> {
    if receiver >= reports.len() {
        return Err(EndpointError::UnknownSite { probe });
    }
    reports
        .get(sender)
        .copied()
        .ok_or(EndpointError::UnknownSite { probe })
}

/// Return one witness for each directed probe whose endpoints differ.
/// Use two opposite probes to check both directions of a coverage edge.
/// The lag belongs to this tick's probe, so callers can change it over time.
pub fn endpoint_mismatches<R: Eq>(
    reports: &[&[R]],
    tick: usize,
    probes: &[Probe],
    warmup: Warmup,
) -> Result<Vec<EndpointMismatch>, EndpointError> {
    let mut mismatches = Vec::new();
    for (probe, edge) in probes.iter().enumerate() {
        let series = probe_series(reports, edge.sender, edge.receiver, probe)?;
        let Some(source_tick) = warmup.source_tick(tick, edge.lag) else {
            continue;
        };
        let current = series
            .get(tick)
            .ok_or(EndpointError::MissingReport { probe, tick })?;
        // The presence of the current tick guarantees all earlier ticks exist.
        if series[source_tick] != *current {
            mismatches.push(EndpointMismatch { probe, source_tick });
        }
    }
    Ok(mismatches)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DeclaredProbe {
    pub sender: usize,
    pub receiver: usize,
    pub live: bool,
    /// Tick of the last delivered view, which can persist after a link closes.
    pub source_tick: Option<usize>,
}

#[derive(Debug, Default, Eq, PartialEq)]
pub struct CoverageChecks {
    pub mismatches: Vec<EndpointMismatch>,
    pub missing: Vec<usize>,
}

impl CoverageChecks {
    pub fn certifies_gluing(&self) -> bool {
        self.mismatches.is_empty() && self.missing.is_empty()
    }
}

#[derive(Debug, Default, Eq, PartialEq)]
pub struct CoverageAudit {
    pub declared: CoverageChecks,
    pub live: CoverageChecks,
}

/// Evaluate all required probes and their live subset at the same tick.
/// Probe IDs index the declared list. An absent view is unresolved even if
/// there are no known mismatches. For an undirected edge, list both directions.
pub fn audit_declared_coverage<R: Eq>(
    reports: &[&[R]],
    tick: usize,
    probes: &[DeclaredProbe],
) -> Result<CoverageAudit, EndpointError> {
    let mut audit = CoverageAudit::default();
    for (probe, edge) in probes.iter().enumerate() {
        let series = probe_series(reports, edge.sender, edge.receiver, probe)?;
        let current = series
            .get(tick)
            .ok_or(EndpointError::MissingReport { probe, tick })?;
        let Some(source_tick) = edge.source_tick else {
            audit.declared.missing.push(probe);
            if edge.live {
                audit.live.missing.push(probe);
            }
            continue;
        };
        if source_tick > tick {
            return Err(EndpointError::FutureSource { probe, source_tick });
        }
        if series[source_tick] != *current {
            let mismatch = EndpointMismatch { probe, source_tick };
            audit.declared.mismatches.push(mismatch);
            if edge.live {
                audit.live.mismatches.push(mismatch);
            }
        }
    }
    Ok(audit)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EarlierViewWitnesses {
    pub latest_agreement: Option<usize>,
    pub latest_mismatch: Option<usize>,
}

/// Find the latest eligible source of each outcome in `[start, tick)`.
/// An empty interval has no witnesses. A missing destination or a reversed
/// interval returns `None`, and a witness does not assert packet delivery.
pub fn earlier_view_witnesses<R: Eq>(
    reports: &[R],
    start: usize,
    tick: usize,
) -> Option<EarlierViewWitnesses> {
    let current = reports.get(tick)?;
    let eligible = reports.get(start..tick)?;
    Some(EarlierViewWitnesses {
        latest_agreement: eligible
            .iter()
            .rposition(|old| old == current)
            .map(|i| start + i),
        latest_mismatch: eligible
            .iter()
            .rposition(|old| old != current)
            .map(|i| start + i),
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidComparison {
    pub comparison: usize,
}

/// Return the least tick in each tick's undirected comparison component.
/// Each comparison is one equality test on the same report stream.
/// These labels themselves form a report trace satisfying every comparison.
pub fn comparison_components(
    ticks: usize,
    comparisons: &[(usize, usize)],
) -> Result<Vec<usize>, InvalidComparison> {
    let mut adjacent = vec![Vec::new(); ticks];
    for (comparison, &(a, b)) in comparisons.iter().enumerate() {
        if a >= ticks || b >= ticks {
            return Err(InvalidComparison { comparison });
        }
        adjacent[a].push(b);
        adjacent[b].push(a);
    }
    let mut component = vec![None; ticks];
    let mut ready = VecDeque::new();
    for start in 0..ticks {
        if component[start].is_some() {
            continue;
        }
        component[start] = Some(start);
        ready.push_back(start);
        while let Some(tick) = ready.pop_front() {
            for &other in &adjacent[tick] {
                if component[other].is_none() {
                    component[other] = Some(start);
                    ready.push_back(other);
                }
            }
        }
    }
    Ok(component.into_iter().map(Option::unwrap).collect())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComparisonEntailmentError {
    Established(InvalidComparison),
    Required(InvalidComparison),
}

#[derive(Debug, Eq, PartialEq)]
pub struct ComparisonEntailment {
    /// Labels satisfy every established equality and separate all disconnected pairs.
    pub component_labels: Vec<usize>,
    /// Indices in the required list whose endpoints have different component labels.
    pub unforced_required: Vec<usize>,
}

fn component_pair(
    labels: &[usize],
    (a, b): (usize, usize),
    comparison: usize,
) -> Result<(usize, usize), InvalidComparison> {
    let (Some(&a), Some(&b)) = (labels.get(a), labels.get(b)) else {
        return Err(InvalidComparison { comparison });
    };
    Ok((a.min(b), a.max(b)))
}

/// Check whether the supplied equalities imply every required comparison.
/// Each vertex is a fixed report slot. Distinct streams must use distinct
/// vertices even at equal ticks. This checks entailment given the established
/// equalities and does not certify that a required packet was delivered.
pub fn comparison_entailment(
    slots: usize,
    established: &[(usize, usize)],
    required: &[(usize, usize)],
) -> Result<ComparisonEntailment, ComparisonEntailmentError> {
    let component_labels = comparison_components(slots, established)
        .map_err(ComparisonEntailmentError::Established)?;
    let mut unforced_required = Vec::new();
    for (comparison, &pair) in required.iter().enumerate() {
        let (a, b) = component_pair(&component_labels, pair, comparison)
            .map_err(ComparisonEntailmentError::Required)?;
        if a != b {
            unforced_required.push(comparison);
        }
    }
    Ok(ComparisonEntailment {
        component_labels,
        unforced_required,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComparisonEvidenceError {
    Agreement(InvalidComparison),
    Mismatch(InvalidComparison),
    Required(InvalidComparison),
    ContradictoryMismatch { comparison: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RequiredComparison {
    ForcedAgreement,
    ForcedMismatch { witness: usize },
    Undetermined,
}

/// Classify required pairs given established equalities and inequalities.
/// Exactness assumes an alphabet large enough to assign one value per equality
/// component. Mismatch witnesses are indices in the supplied mismatch list.
pub fn classify_comparison_evidence(
    slots: usize,
    agreements: &[(usize, usize)],
    mismatches: &[(usize, usize)],
    required: &[(usize, usize)],
) -> Result<Vec<RequiredComparison>, ComparisonEvidenceError> {
    let labels =
        comparison_components(slots, agreements).map_err(ComparisonEvidenceError::Agreement)?;
    let mut observed = HashMap::new();
    for (comparison, &pair) in mismatches.iter().enumerate() {
        let key =
            component_pair(&labels, pair, comparison).map_err(ComparisonEvidenceError::Mismatch)?;
        if key.0 == key.1 {
            return Err(ComparisonEvidenceError::ContradictoryMismatch { comparison });
        }
        observed.entry(key).or_insert(comparison);
    }
    required
        .iter()
        .enumerate()
        .map(|(comparison, &pair)| {
            let key = component_pair(&labels, pair, comparison)
                .map_err(ComparisonEvidenceError::Required)?;
            let outcome = if key.0 == key.1 {
                RequiredComparison::ForcedAgreement
            } else if let Some(&witness) = observed.get(&key) {
                RequiredComparison::ForcedMismatch { witness }
            } else {
                RequiredComparison::Undetermined
            };
            Ok(outcome)
        })
        .collect()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BinaryComparison {
    pub endpoints: (usize, usize),
    pub mismatch: bool,
}

#[derive(Debug, Eq, PartialEq)]
pub enum BinaryComparisonError {
    Established(InvalidComparison),
    Required(InvalidComparison),
    /// The identified input edges form an odd-parity closed walk from `start`.
    Contradiction {
        start: usize,
        walk: Vec<usize>,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct BinaryComparisonAudit {
    pub model: Vec<bool>,
    /// A Boolean value is the forced mismatch flag. `None` leaves both outcomes possible.
    pub required_parities: Vec<Option<bool>>,
}

#[derive(Clone, Copy)]
struct BinarySlot {
    root: usize,
    value: bool,
    parent: Option<(usize, usize)>,
}

/// Propagate two-valued comparison constraints and recover a witness on failure.
pub fn audit_binary_comparisons(
    slots: usize,
    established: &[BinaryComparison],
    required: &[(usize, usize)],
) -> Result<BinaryComparisonAudit, BinaryComparisonError> {
    let mut neighbors = vec![Vec::new(); slots];
    for (
        comparison,
        &BinaryComparison {
            endpoints: (a, b), ..
        },
    ) in established.iter().enumerate()
    {
        if a >= slots || b >= slots {
            return Err(BinaryComparisonError::Established(InvalidComparison {
                comparison,
            }));
        }
        neighbors[a].push((b, comparison));
        neighbors[b].push((a, comparison));
    }
    let mut assigned = vec![None; slots];
    let mut ready = VecDeque::new();
    for root in 0..slots {
        if assigned[root].is_some() {
            continue;
        }
        assigned[root] = Some(BinarySlot {
            root,
            value: false,
            parent: None,
        });
        ready.push_back(root);
        while let Some(slot) = ready.pop_front() {
            let value = assigned[slot].unwrap().value;
            for &(other, edge) in &neighbors[slot] {
                let expected = value ^ established[edge].mismatch;
                if let Some(prior) = assigned[other] {
                    if prior.value != expected {
                        let mut walk = Vec::new();
                        for (mut from, reverse) in [(slot, false), (other, true)] {
                            let begin = walk.len();
                            while let Some((parent, comparison)) = assigned[from].unwrap().parent {
                                walk.push(comparison);
                                from = parent;
                            }
                            if reverse {
                                walk[begin..].reverse();
                            }
                        }
                        walk.push(edge);
                        return Err(BinaryComparisonError::Contradiction { start: slot, walk });
                    }
                } else {
                    assigned[other] = Some(BinarySlot {
                        root,
                        value: expected,
                        parent: Some((slot, edge)),
                    });
                    ready.push_back(other);
                }
            }
        }
    }
    let assigned: Vec<_> = assigned.into_iter().map(Option::unwrap).collect();
    let mut required_parities = Vec::with_capacity(required.len());
    for (comparison, &(a, b)) in required.iter().enumerate() {
        let (Some(a), Some(b)) = (assigned.get(a), assigned.get(b)) else {
            return Err(BinaryComparisonError::Required(InvalidComparison {
                comparison,
            }));
        };
        required_parities.push((a.root == b.root).then_some(a.value ^ b.value));
    }
    Ok(BinaryComparisonAudit {
        model: assigned.into_iter().map(|slot| slot.value).collect(),
        required_parities,
    })
}

/// Check a contradiction witness against the original indexed observations.
pub fn verify_odd_binary_walk(
    slots: usize,
    established: &[BinaryComparison],
    start: usize,
    walk: &[usize],
) -> bool {
    let mut at = start;
    let mut odd = false;
    for &edge in walk {
        let Some(&BinaryComparison {
            endpoints: (a, b),
            mismatch,
        }) = established.get(edge)
        else {
            return false;
        };
        if a >= slots || b >= slots {
            return false;
        }
        if at == a {
            at = b;
        } else if at == b {
            at = a;
        } else {
            return false;
        }
        odd ^= mismatch;
    }
    at == start && odd
}

#[derive(Debug, Eq, PartialEq)]
pub enum FiniteComparisonError {
    Input(ComparisonEvidenceError),
    NoModel,
}

#[derive(Debug, Eq, PartialEq)]
pub struct FiniteComparisonAudit {
    pub model: Vec<usize>,
    /// A Boolean value is the forced mismatch flag. `None` permits both outcomes.
    pub required_mismatches: Vec<Option<bool>>,
}

fn color_mismatch_components(
    roots: &[usize],
    mismatches: &[(usize, usize)],
    colors: usize,
) -> Option<Vec<usize>> {
    let mut component = vec![0; roots.len()];
    let mut count = 0;
    for (slot, &root) in roots.iter().enumerate() {
        if slot == root {
            component[slot] = count;
            count += 1;
        } else {
            // Component labels are the least slot in the component.
            component[slot] = component[root];
        }
    }
    let mut neighbors = vec![Vec::new(); count];
    for &(a, b) in mismatches {
        let (a, b) = (component[a], component[b]);
        if a == b {
            return None;
        }
        neighbors[a].push(b);
        neighbors[b].push(a);
    }
    if colors >= count {
        return Some(component);
    }
    let mut order: Vec<_> = (0..count).collect();
    order.sort_by_key(|&vertex| std::cmp::Reverse(neighbors[vertex].len()));
    let unassigned = usize::MAX;
    let mut labels = vec![unassigned; count];
    let mut next_color = vec![0; count];
    let mut used_colors = vec![0; count + 1];
    let mut depth = 0;
    while depth < count {
        let vertex = order[depth];
        // Any unused color can be renamed to the first unused color.
        let limit = colors.min(used_colors[depth] + 1);
        let permitted = (next_color[depth]..limit).find(|&candidate| {
            neighbors[vertex]
                .iter()
                .all(|&other| labels[other] != candidate)
        });
        if let Some(color) = permitted {
            labels[vertex] = color;
            next_color[depth] = color + 1;
            used_colors[depth + 1] = used_colors[depth].max(color + 1);
            depth += 1;
        } else {
            next_color[depth] = 0;
            if depth == 0 {
                return None;
            }
            depth -= 1;
            labels[order[depth]] = unassigned;
        }
    }
    Some(component.into_iter().map(|vertex| labels[vertex]).collect())
}

fn finite_comparison_roots(
    slots: usize,
    agreements: &[(usize, usize)],
    mismatches: &[(usize, usize)],
    required: &[(usize, usize)],
) -> Result<Vec<usize>, FiniteComparisonError> {
    let roots = comparison_components(slots, agreements)
        .map_err(|error| FiniteComparisonError::Input(ComparisonEvidenceError::Agreement(error)))?;
    for (index, &pair) in mismatches.iter().enumerate() {
        component_pair(&roots, pair, index)
            .map_err(|e| FiniteComparisonError::Input(ComparisonEvidenceError::Mismatch(e)))?;
    }
    for (index, &pair) in required.iter().enumerate() {
        component_pair(&roots, pair, index)
            .map_err(|e| FiniteComparisonError::Input(ComparisonEvidenceError::Required(e)))?;
    }
    Ok(roots)
}

/// Classify comparisons over `0..colors` by exact search on equality components.
/// Each required pair is checked independently against the original evidence.
/// Search can take exponential time when the palette is smaller than the graph.
pub fn audit_finite_comparisons(
    slots: usize,
    colors: usize,
    agreements: &[(usize, usize)],
    mismatches: &[(usize, usize)],
    required: &[(usize, usize)],
) -> Result<FiniteComparisonAudit, FiniteComparisonError> {
    let roots = finite_comparison_roots(slots, agreements, mismatches, required)?;
    let invalid_agreement = |e| FiniteComparisonError::Input(ComparisonEvidenceError::Agreement(e));
    let model = color_mismatch_components(&roots, mismatches, colors)
        .ok_or(FiniteComparisonError::NoModel)?;
    let mut extended_agreements = agreements.to_vec();
    let mut extended_mismatches = mismatches.to_vec();
    let mut required_mismatches = Vec::with_capacity(required.len());
    for &(a, b) in required {
        let differs = model[a] != model[b];
        let alternative = if differs {
            extended_agreements.push((a, b));
            let joined =
                comparison_components(slots, &extended_agreements).map_err(invalid_agreement)?;
            extended_agreements.pop();
            color_mismatch_components(&joined, mismatches, colors)
        } else {
            extended_mismatches.push((a, b));
            let result = color_mismatch_components(&roots, &extended_mismatches, colors);
            extended_mismatches.pop();
            result
        };
        required_mismatches.push(alternative.is_none().then_some(differs));
    }
    Ok(FiniteComparisonAudit {
        model,
        required_mismatches,
    })
}

#[derive(Debug, Eq, PartialEq)]
pub struct FiniteDefectMinimum {
    pub model: Vec<usize>,
    /// Required comparison indices that mismatch in this minimizing model.
    /// Repeated pairs count as separate comparison occurrences.
    pub mismatches: Vec<usize>,
}

fn mismatch_indices(model: &[usize], required: &[(usize, usize)]) -> Vec<usize> {
    required
        .iter()
        .enumerate()
        .filter_map(|(index, &(a, b))| (model[a] != model[b]).then_some(index))
        .collect()
}

/// Minimize the number of mismatching requirements in one shared finite model.
/// The hard evidence stays fixed. Exact waiver search can take exponential time.
pub fn minimize_finite_defect(
    slots: usize,
    colors: usize,
    agreements: &[(usize, usize)],
    mismatches: &[(usize, usize)],
    required: &[(usize, usize)],
) -> Result<FiniteDefectMinimum, FiniteComparisonError> {
    let roots = finite_comparison_roots(slots, agreements, mismatches, required)?;
    let model = color_mismatch_components(&roots, mismatches, colors)
        .ok_or(FiniteComparisonError::NoModel)?;
    let initial = FiniteDefectMinimum {
        mismatches: mismatch_indices(&model, required),
        model,
    };
    let mut retained = agreements.to_vec();
    for budget in 0..initial.mismatches.len() {
        let mut waived: Vec<_> = (0..budget).collect();
        loop {
            retained.truncate(agreements.len());
            retained.extend(
                required
                    .iter()
                    .copied()
                    .enumerate()
                    .filter_map(|(index, pair)| {
                        waived.binary_search(&index).is_err().then_some(pair)
                    }),
            );
            let joined = comparison_components(slots, &retained).map_err(|error| {
                FiniteComparisonError::Input(ComparisonEvidenceError::Agreement(error))
            })?;
            if let Some(model) = color_mismatch_components(&joined, mismatches, colors) {
                return Ok(FiniteDefectMinimum {
                    mismatches: mismatch_indices(&model, required),
                    model,
                });
            }
            let Some(pivot) = (0..budget)
                .rev()
                .find(|&i| waived[i] < required.len() - budget + i)
            else {
                break;
            };
            waived[pivot] += 1;
            let first = waived[pivot];
            for (offset, index) in waived[pivot + 1..].iter_mut().enumerate() {
                *index = first + offset + 1;
            }
        }
    }
    Ok(initial)
}

#[derive(Clone, Copy, Debug)]
pub enum DefectMetric<'a> {
    Indicator { colors: usize },
    ProfileL1(&'a [Vec<BigRational>]),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedComparison {
    pub endpoints: (usize, usize),
    pub weight: BigRational,
}

#[derive(Debug, Eq, PartialEq)]
pub struct WeightedDefectMinimum {
    pub model: Vec<usize>,
    pub cost: BigRational,
}

#[derive(Debug, Eq, PartialEq)]
pub enum WeightedDefectError {
    Comparison(FiniteComparisonError),
    NegativeWeight { comparison: usize },
    ProfileWidth { profile: usize },
    DuplicateProfile { first: usize, later: usize },
}

fn weighted_cost(
    metric: DefectMetric<'_>,
    a: usize,
    b: usize,
    weight: &BigRational,
) -> BigRational {
    if a == b || *weight == BigRational::default() {
        return BigRational::default();
    }
    match metric {
        DefectMetric::Indicator { .. } => weight.clone(),
        DefectMetric::ProfileL1(profiles) => {
            let distance: BigRational = profiles[a]
                .iter()
                .zip(&profiles[b])
                .map(|(x, y)| if x < y { y - x } else { x - y })
                .sum();
            weight * distance
        }
    }
}

/// Minimize the weighted endpoint defect over the declared finite palette.
/// The search rejects assignments contradicting hard comparisons and prunes
/// partial assignments whose determined cost already meets the best total.
pub fn minimize_weighted_defect(
    slots: usize,
    metric: DefectMetric<'_>,
    agreements: &[(usize, usize)],
    mismatches: &[(usize, usize)],
    required: &[WeightedComparison],
) -> Result<WeightedDefectMinimum, WeightedDefectError> {
    let palette_size = match metric {
        DefectMetric::Indicator { colors } => colors,
        DefectMetric::ProfileL1(profiles) => {
            let width = profiles.first().map_or(0, Vec::len);
            let mut seen = HashMap::new();
            for (profile, values) in profiles.iter().enumerate() {
                if values.len() != width {
                    return Err(WeightedDefectError::ProfileWidth { profile });
                }
                if let Some(first) = seen.insert(values.as_slice(), profile) {
                    return Err(WeightedDefectError::DuplicateProfile {
                        first,
                        later: profile,
                    });
                }
            }
            profiles.len()
        }
    };
    let zero = BigRational::default();
    for (comparison, probe) in required.iter().enumerate() {
        if probe.weight < zero {
            return Err(WeightedDefectError::NegativeWeight { comparison });
        }
    }
    let pairs: Vec<_> = required.iter().map(|probe| probe.endpoints).collect();
    let roots = finite_comparison_roots(slots, agreements, mismatches, &pairs)
        .map_err(WeightedDefectError::Comparison)?;
    let model = color_mismatch_components(&roots, mismatches, palette_size).ok_or(
        WeightedDefectError::Comparison(FiniteComparisonError::NoModel),
    )?;
    let cost = required
        .iter()
        .map(|probe| {
            let (a, b) = probe.endpoints;
            weighted_cost(metric, model[a], model[b], &probe.weight)
        })
        .sum();
    let mut best = WeightedDefectMinimum { model, cost };
    if best.cost == zero {
        return Ok(best);
    }

    let mut hard = vec![Vec::new(); slots];
    for &(a, b) in mismatches {
        let (a, b) = (roots[a], roots[b]);
        hard[a].push(b);
        hard[b].push(a);
    }
    let mut soft = vec![Vec::new(); slots];
    for probe in required {
        let (a, b) = probe.endpoints;
        let (a, b) = (roots[a], roots[b]);
        if a != b && probe.weight != zero {
            soft[a].push((b, &probe.weight));
            soft[b].push((a, &probe.weight));
        }
    }
    let mut order: Vec<_> = (0..slots).filter(|&slot| roots[slot] == slot).collect();
    order.sort_by_key(|&slot| std::cmp::Reverse((hard[slot].len(), soft[slot].len())));
    let colors = match metric {
        DefectMetric::Indicator { .. } => palette_size.min(order.len()),
        DefectMetric::ProfileL1(_) => palette_size,
    };
    let mut assigned = vec![None; slots];
    let mut next = vec![0; order.len()];
    let mut partial = vec![zero.clone(); order.len()];
    let mut depth = 0;
    loop {
        let vertex = order[depth];
        let candidate = (next[depth]..colors).find_map(|color| {
            if hard[vertex]
                .iter()
                .any(|&other| assigned[other] == Some(color))
            {
                return None;
            }
            let added: BigRational = soft[vertex]
                .iter()
                .filter_map(|&(other, weight)| {
                    assigned[other].map(|label| weighted_cost(metric, color, label, weight))
                })
                .sum();
            let cost = &partial[depth] + added;
            (cost < best.cost).then_some((color, cost))
        });
        if let Some((color, cost)) = candidate {
            next[depth] = color + 1;
            assigned[vertex] = Some(color);
            if depth + 1 == order.len() {
                best = WeightedDefectMinimum {
                    model: roots.iter().map(|&root| assigned[root].unwrap()).collect(),
                    cost,
                };
                if best.cost == zero {
                    break;
                }
                assigned[vertex] = None;
            } else {
                depth += 1;
                partial[depth] = cost;
            }
        } else {
            next[depth] = 0;
            if depth == 0 {
                break;
            }
            depth -= 1;
            assigned[order[depth]] = None;
        }
    }
    Ok(best)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SeedCoverageError {
    Shape,
    NonEarlierSource { stream: usize, tick: usize },
    Mismatch { stream: usize, tick: usize },
}

#[derive(Debug, Eq, PartialEq)]
pub struct SeedCoverage {
    /// For each stream and tick, a seed tick reached by the supplied copy chain.
    pub origins: Vec<Vec<usize>>,
    pub distinct_seed_reports: Vec<usize>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct SeedProductAudit {
    pub coverage: SeedCoverage,
    pub joint_capacity: BigUint,
    pub first_collision: Option<ReportCollision>,
}

/// Validate the earlier-copy evidence, multiply the exact seed counts, and
/// identify the first repeated joint report. Every listed stream participates
/// in each tuple. With zero streams, `seed` gives the observation count and
/// the only possible tuple is empty, so the empty product is one.
pub fn audit_seed_product<R: Eq + Hash>(
    reports: &[&[R]],
    seed: usize,
    sources: &[&[usize]],
) -> Result<SeedProductAudit, SeedCoverageError> {
    let coverage = trace_seed_coverage(reports, seed, sources)?;
    let joint_capacity = coverage
        .distinct_seed_reports
        .iter()
        .copied()
        .map(BigUint::from)
        .product();
    let ticks = reports.first().map_or(seed, |series| series.len());
    let trace: Vec<Vec<&R>> = (0..ticks)
        .map(|tick| reports.iter().map(|series| &series[tick]).collect())
        .collect();
    Ok(SeedProductAudit {
        coverage,
        joint_capacity,
        first_collision: rank_trace(&trace).err(),
    })
}

/// Replay one earlier successful comparison per stream at every post-seed tick.
/// Entry `sources[stream][i]` gives the source for tick `seed + i`.
/// Streams and their source schedules must have a common observation length.
pub fn trace_seed_coverage<R: Eq + Hash>(
    reports: &[&[R]],
    seed: usize,
    sources: &[&[usize]],
) -> Result<SeedCoverage, SeedCoverageError> {
    let ticks = reports.first().map_or(seed, |series| series.len());
    if seed > ticks || reports.len() != sources.len() {
        return Err(SeedCoverageError::Shape);
    }
    let mut origins = Vec::with_capacity(reports.len());
    let mut distinct_seed_reports = Vec::with_capacity(reports.len());
    for (stream, (&series, &schedule)) in reports.iter().zip(sources).enumerate() {
        if series.len() != ticks || schedule.len() != ticks - seed {
            return Err(SeedCoverageError::Shape);
        }
        let mut origin: Vec<_> = (0..seed).collect();
        for (offset, &source) in schedule.iter().enumerate() {
            let tick = seed + offset;
            if source >= tick {
                return Err(SeedCoverageError::NonEarlierSource { stream, tick });
            }
            if series[source] != series[tick] {
                return Err(SeedCoverageError::Mismatch { stream, tick });
            }
            origin.push(origin[source]);
        }
        origins.push(origin);
        distinct_seed_reports.push(series[..seed].iter().collect::<HashSet<_>>().len());
    }
    Ok(SeedCoverage {
        origins,
        distinct_seed_reports,
    })
}
