//! Declared branch exploration. No demand or authority is generated here.
//! AuthorityEffect: None.
use crate::candidates::{Bounds, Item, Measure};
use crate::engine::{apply_authorized, attach_branches, evaluate, License, Node};
use crate::grades::Grade;
use omega_wdp::primitives::separability::{collapsed_pairs, separable};
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selection {
    pub class_index: usize,
    pub justification: String,
}

pub trait SearchPolicy {
    fn policy_id(&self) -> &str;
    fn select(&self, branched: &Node) -> Vec<Selection>;
}

pub struct ExploreAll;
impl SearchPolicy for ExploreAll {
    fn policy_id(&self) -> &str {
        "explore_all"
    }
    fn select(&self, branched: &Node) -> Vec<Selection> {
        (0..branched.children.len())
            .map(|class_index| Selection {
                class_index,
                justification: "explore every retained class".into(),
            })
            .collect()
    }
}

pub struct ExploreSubset {
    pub indices: Vec<usize>,
}
impl SearchPolicy for ExploreSubset {
    fn policy_id(&self) -> &str {
        "explore_subset"
    }
    fn select(&self, _branched: &Node) -> Vec<Selection> {
        self.indices
            .iter()
            .map(|&class_index| Selection {
                class_index,
                justification: "explore the declared subset".into(),
            })
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExploreRefusal {
    NoTieSet,
    Kernel(String),
    A1TieSetMismatch {
        attached: usize,
        retained: usize,
    },
    A2SelectionOutsideTieSet {
        class_index: usize,
        tie_size: usize,
    },
    A3BlankJustification {
        class_index: usize,
    },
    A3NonAsciiJustification,
    A3GuardedWord {
        word: String,
    },
    A3GradeAboveRepresentation {
        grade: Grade,
    },
    A4NotReplayCertified {
        class_index: usize,
    },
    A5CensusMismatch {
        explored: usize,
        pruned: usize,
        open: usize,
        tie_size: usize,
    },
}

#[derive(Debug, Clone)]
pub struct BranchRecord {
    pub node_id: String,
    pub tie_set: Vec<String>,
    pub selected: Vec<String>,
    pub policy_id: String,
    pub justification: String,
    pub downstream_score: Vec<(String, Vec<(String, usize)>)>,
    pub kind: String,
    pub grade: Grade,
    pub scope: String,
}

#[derive(Debug, Clone)]
pub struct PruneRecord {
    pub node_id: String,
    pub dropped: String,
    pub reason: String,
}
#[derive(Debug, Clone)]
pub struct ExploreResult {
    pub record: BranchRecord,
    pub prunes: Vec<PruneRecord>,
    pub expanded: Vec<(String, Node)>,
    pub open: Vec<String>,
}

const GUARDED: [&str; 22] = [
    "canonical",
    "canonically",
    "canonicity",
    "complete",
    "completely",
    "completeness",
    "equivalence",
    "equivalences",
    "equivalent",
    "equivalently",
    "forced",
    "forcedly",
    "forcing",
    "free",
    "freely",
    "freeness",
    "minimal",
    "minimality",
    "minimally",
    "universal",
    "universality",
    "universally",
];

pub fn check_kind_and_grade(
    kind: &str,
    grade: Grade,
    justification: &str,
    scope: &str,
) -> Result<(), ExploreRefusal> {
    if kind != "chosen" && kind != "constructed" {
        return Err(ExploreRefusal::Kernel("DCNF_INVALID_KIND".into()));
    }
    if grade > Grade::Representation {
        return Err(ExploreRefusal::A3GradeAboveRepresentation { grade });
    }
    if !justification.is_ascii() {
        return Err(ExploreRefusal::A3NonAsciiJustification);
    }
    let folded: String = justification
        .chars()
        .filter(|c| !c.is_control() || c.is_ascii_whitespace())
        .collect();
    for word in folded
        .split(|c: char| !c.is_ascii_alphabetic())
        .filter(|word| !word.is_empty())
    {
        let word = word.to_ascii_lowercase();
        if scope.trim().is_empty() && GUARDED.contains(&word.as_str()) {
            return Err(ExploreRefusal::A3GuardedWord { word });
        }
    }
    Ok(())
}

pub fn census_ok(
    explored: usize,
    pruned: usize,
    open: usize,
    tie_size: usize,
) -> Result<(), ExploreRefusal> {
    if explored
        .checked_add(pruned)
        .and_then(|v| v.checked_add(open))
        != Some(tie_size)
    {
        return Err(ExploreRefusal::A5CensusMismatch {
            explored,
            pruned,
            open,
            tie_size,
        });
    }
    Ok(())
}

fn py_tuple(parts: &[String]) -> String {
    match parts.len() {
        0 => "()".into(),
        1 => format!("({},)", parts[0]),
        _ => format!("({})", parts.join(", ")),
    }
}

// Compute the class-key projection for the local two-item grammar without
// producing a regime or spending an authorization.
fn branch_key(parent: &Node, index: usize) -> Result<String, ExploreRefusal> {
    let child = parent
        .children
        .get(index)
        .ok_or_else(|| ExploreRefusal::Kernel("missing child".into()))?;
    let delta = child
        .proposals
        .last()
        .and_then(|p| p.delta.as_ref())
        .ok_or_else(|| ExploreRefusal::Kernel("missing delta".into()))?;
    let [Item::NewForm(arity), Item::NewInst(form, args)] = delta.as_slice() else {
        return Err(ExploreRefusal::Kernel(
            "unsupported candidate grammar".into(),
        ));
    };
    if *form != parent.regime.n_forms() || *arity != args.len() {
        return Err(ExploreRefusal::Kernel(
            "invalid candidate projection".into(),
        ));
    }
    let mut occupancy: Vec<(usize, Vec<Vec<usize>>)> = parent
        .regime
        .forms()
        .iter()
        .enumerate()
        .map(|(form_id, arity)| {
            let instances: BTreeSet<Vec<usize>> = parent
                .regime
                .insts()
                .iter()
                .filter(|inst| inst.form == form_id)
                .map(|inst| inst.args.iter().map(|mark| mark.0).collect())
                .collect();
            (*arity, instances.into_iter().collect())
        })
        .collect();
    occupancy.push((*arity, vec![args.iter().map(|mark| mark.0).collect()]));
    occupancy.sort();
    let pieces: Vec<String> = occupancy
        .iter()
        .map(|(arity, instances)| {
            let tuples: Vec<String> = instances
                .iter()
                .map(|args| py_tuple(&args.iter().map(usize::to_string).collect::<Vec<_>>()))
                .collect();
            format!("({}, {})", arity, py_tuple(&tuples))
        })
        .collect();
    Ok(format!(
        "class_{index}|({}, {})",
        parent.regime.n_data(),
        py_tuple(&pieces)
    ))
}

pub fn explore(
    node: &Node,
    policy: &dyn SearchPolicy,
    measure: Measure,
    bounds: Bounds,
    node_id: &str,
) -> Result<ExploreResult, ExploreRefusal> {
    let evaluated = evaluate(node, measure, bounds).map_err(ExploreRefusal::Kernel)?;
    let result = evaluated
        .eval_result
        .as_ref()
        .ok_or(ExploreRefusal::NoTieSet)?;
    if result.cost.is_none() || evaluated.requirement.is_none() {
        return Err(ExploreRefusal::NoTieSet);
    }
    let req = evaluated.requirement.ok_or(ExploreRefusal::NoTieSet)?;
    let retained = result.classes.len();
    let branched = attach_branches(&evaluated).map_err(ExploreRefusal::Kernel)?;
    if branched.children.len() != retained {
        return Err(ExploreRefusal::A1TieSetMismatch {
            attached: branched.children.len(),
            retained,
        });
    }
    let keys: Vec<String> = (0..retained)
        .map(|i| branch_key(&branched, i))
        .collect::<Result<_, _>>()?;
    let selections = policy.select(&branched);
    for selection in &selections {
        if selection.class_index >= retained {
            return Err(ExploreRefusal::A2SelectionOutsideTieSet {
                class_index: selection.class_index,
                tie_size: retained,
            });
        }
        if selection.justification.trim().is_empty() {
            return Err(ExploreRefusal::A3BlankJustification {
                class_index: selection.class_index,
            });
        }
    }
    let mut selected_indices = Vec::new();
    let mut expanded = Vec::new();
    let mut prunes = Vec::new();
    let mut downstream_score = Vec::new();
    for selection in &selections {
        let i = selection.class_index;
        if selected_indices.contains(&i) {
            continue;
        }
        selected_indices.push(i);
        let license = License {
            granted: true,
            granter: policy.policy_id().into(),
            scope: selection.justification.clone(),
            target_class: i64::try_from(i)
                .map_err(|_| ExploreRefusal::Kernel("class index overflow".into()))?,
        };
        let Some(out) = apply_authorized(&branched.children[i], &license) else {
            prunes.push(PruneRecord {
                node_id: node_id.into(),
                dropped: keys[i].clone(),
                reason: "layer1_refused_apply".into(),
            });
            continue;
        };
        if !out.certified() {
            return Err(ExploreRefusal::A4NotReplayCertified { class_index: i });
        }
        let separates = separable(&out.regime, req.i, req.j);
        downstream_score.push((
            keys[i].clone(),
            vec![
                ("separates".into(), usize::from(separates)),
                (
                    "leftover_collapsed_pairs".into(),
                    collapsed_pairs(&out.regime).len(),
                ),
            ],
        ));
        if separates {
            expanded.push((keys[i].clone(), out));
        } else {
            prunes.push(PruneRecord {
                node_id: node_id.into(),
                dropped: keys[i].clone(),
                reason: "does_not_separate_requirement".into(),
            });
        }
    }
    let open: Vec<String> = keys
        .iter()
        .enumerate()
        .filter(|(i, _)| !selected_indices.contains(i))
        .map(|(_, key)| key.clone())
        .collect();
    census_ok(expanded.len(), prunes.len(), open.len(), retained)?;
    let justifications: BTreeSet<&str> = selections
        .iter()
        .map(|s| s.justification.as_str())
        .collect();
    let justification = if justifications.is_empty() {
        "no branch authorized".into()
    } else {
        justifications.into_iter().collect::<Vec<_>>().join("; ")
    };
    check_kind_and_grade("chosen", Grade::Representation, &justification, "")?;
    let selected = selected_indices
        .into_iter()
        .map(|i| keys[i].clone())
        .collect();
    Ok(ExploreResult {
        record: BranchRecord {
            node_id: node_id.into(),
            tie_set: keys,
            selected,
            policy_id: policy.policy_id().into(),
            justification,
            downstream_score,
            kind: "chosen".into(),
            grade: Grade::Representation,
            scope: String::new(),
        },
        prunes,
        expanded,
        open,
    })
}

/// Run the bounded Driver A demonstration; no receipt file is read or written.
pub fn driver_a_receipt() -> Result<crate::jsonfmt::Json, String> {
    use crate::engine::{genesis_f_node, genesis_l_node};
    use crate::jsonfmt::Json;
    use std::collections::BTreeMap;

    struct Probe {
        index: usize,
        reason: &'static str,
    }
    impl SearchPolicy for Probe {
        fn policy_id(&self) -> &str {
            "receipt_probe"
        }
        fn select(&self, _node: &Node) -> Vec<Selection> {
            vec![Selection {
                class_index: self.index,
                justification: self.reason.into(),
            }]
        }
    }
    fn number(n: usize) -> Result<Json, String> {
        i64::try_from(n)
            .map(Json::Int)
            .map_err(|_| "receipt integer overflow".into())
    }
    let bounds = Bounds { max_arity: 2 };
    let l = explore(&genesis_l_node(), &ExploreAll, Measure::Mu1, bounds, "L")
        .map_err(|error| format!("{error:?}"))?;
    let f = explore(
        &genesis_f_node(),
        &ExploreSubset { indices: vec![0] },
        Measure::Mu1,
        bounds,
        "F",
    )
    .map_err(|error| format!("{error:?}"))?;
    let a2 = explore(
        &genesis_l_node(),
        &Probe {
            index: 101,
            reason: "fabricated branch",
        },
        Measure::Mu1,
        bounds,
        "L",
    );
    let a3_word = explore(
        &genesis_l_node(),
        &Probe {
            index: 0,
            reason: "this branch is forced",
        },
        Measure::Mu1,
        bounds,
        "L",
    );
    let a3_grade = check_kind_and_grade("chosen", Grade::Derivation, "chosen", "");
    let a5 = census_ok(1, 0, 0, l.record.tie_set.len());
    let mut scores = BTreeMap::new();
    for (key, score) in &l.record.downstream_score {
        let mut entries = BTreeMap::new();
        for (name, value) in score {
            entries.insert(name.clone(), number(*value)?);
        }
        scores.insert(key.clone(), Json::Object(entries));
    }
    let mut result = BTreeMap::new();
    result.insert(
        "A2_fabricated_branch_refused".into(),
        Json::Bool(matches!(
            a2,
            Err(ExploreRefusal::A2SelectionOutsideTieSet { .. })
        )),
    );
    result.insert(
        "A3_forced_wording_refused".into(),
        Json::Bool(matches!(a3_word, Err(ExploreRefusal::A3GuardedWord { .. }))),
    );
    result.insert(
        "A3_grade_inflation_refused".into(),
        Json::Bool(matches!(
            a3_grade,
            Err(ExploreRefusal::A3GradeAboveRepresentation { .. })
        )),
    );
    result.insert(
        "A5_silent_prune_refused".into(),
        Json::Bool(matches!(a5, Err(ExploreRefusal::A5CensusMismatch { .. }))),
    );
    result.insert("F_tie_set_size".into(), number(f.record.tie_set.len())?);
    result.insert("F_selected_size".into(), number(f.record.selected.len())?);
    result.insert("F_open_size".into(), number(f.open.len())?);
    result.insert(
        "F_retained_not_explored_stay_open".into(),
        Json::Bool(
            f.record.tie_set.len().checked_sub(f.record.selected.len()) == Some(f.open.len()),
        ),
    );
    result.insert("L_tie_set_size".into(), number(l.record.tie_set.len())?);
    result.insert("L_selected_size".into(), number(l.record.selected.len())?);
    result.insert("L_expanded_size".into(), number(l.expanded.len())?);
    result.insert(
        "L_pruned".into(),
        Json::Array(
            l.prunes
                .iter()
                .map(|p| Json::Array(vec![Json::str(&p.dropped), Json::str(&p.reason)]))
                .collect(),
        ),
    );
    result.insert("L_open_size".into(), number(l.open.len())?);
    result.insert(
        "L_all_expansions_replay_certified".into(),
        Json::Bool(l.expanded.iter().all(|(_, node)| node.certified())),
    );
    result.insert("L_record_kind".into(), Json::str(&l.record.kind));
    result.insert(
        "L_record_grade".into(),
        Json::str(l.record.grade.label().to_ascii_uppercase()),
    );
    result.insert("L_policy_id".into(), Json::str(&l.record.policy_id));
    result.insert("L_downstream_scores".into(), Json::Object(scores));
    Ok(Json::Object(result))
}
