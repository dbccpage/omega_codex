
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellValue {
    Concrete(String),
    Null,
}

pub type SqlTuple = BTreeMap<String, CellValue>;

#[derive(Debug, Clone)]
pub struct SqlRelation {
    pub schema: Vec<String>,
    pub tuples: Vec<SqlTuple>,
}

impl SqlRelation {
    pub fn cardinality(&self) -> usize {
        self.tuples.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tuples.is_empty()
    }
}

#[derive(Debug, Clone)]
pub struct FunctionalDependency {
    pub lhs: BTreeSet<String>,
    pub rhs: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct TupleGeneratingDependency {
    pub premise_attrs: Vec<String>,
    pub conclusion_attrs: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ChaseResult {
    pub original_tuples: usize,
    pub chased_tuples: usize,
    pub new_tuples_generated: usize,
    pub fixpoint_reached: bool,
}

pub fn chase_step(relation: &SqlRelation, fd: &FunctionalDependency) -> SqlRelation {
    let groups: BTreeMap<Vec<CellValue>, Vec<&SqlTuple>> =
        relation
            .tuples
            .iter()
            .fold(BTreeMap::new(), |mut acc, tuple| {
                let key: Vec<CellValue> = fd
                    .lhs
                    .iter()
                    .map(|col| tuple.get(col).cloned().unwrap_or(CellValue::Null))
                    .collect();
                acc.entry(key).or_default().push(tuple);
                acc
            });

    let tuples: Vec<SqlTuple> = groups
        .values()
        .flat_map(|group| {
            let canonical_rhs: BTreeMap<String, CellValue> = fd
                .rhs
                .iter()
                .map(|col| {
                    let val = group
                        .iter()
                        .filter_map(|t| t.get(col))
                        .find(|v| matches!(v, CellValue::Concrete(_)))
                        .cloned()
                        .unwrap_or(CellValue::Null);
                    (col.clone(), val)
                })
                .collect();

            group.iter().map(move |t| {
                let mut new_tuple = (*t).clone();
                canonical_rhs.iter().for_each(|(k, v)| {
                    new_tuple.insert(k.clone(), v.clone());
                });
                new_tuple
            })
        })
        .collect();

    SqlRelation {
        schema: relation.schema.clone(),
        tuples,
    }
}

pub fn fd_satisfied(relation: &SqlRelation, fd: &FunctionalDependency) -> bool {
    let groups: BTreeMap<Vec<CellValue>, BTreeSet<Vec<CellValue>>> =
        relation
            .tuples
            .iter()
            .fold(BTreeMap::new(), |mut acc, tuple| {
                let lhs_key: Vec<CellValue> = fd
                    .lhs
                    .iter()
                    .map(|col| tuple.get(col).cloned().unwrap_or(CellValue::Null))
                    .collect();
                let rhs_val: Vec<CellValue> = fd
                    .rhs
                    .iter()
                    .map(|col| tuple.get(col).cloned().unwrap_or(CellValue::Null))
                    .collect();
                acc.entry(lhs_key).or_default().insert(rhs_val);
                acc
            });

    groups.values().all(|rhs_set| rhs_set.len() <= 1)
}

#[derive(Debug, Clone)]
pub struct DatalogRule {
    pub head_predicate: String,
    pub head_vars: Vec<String>,
    pub body: Vec<DatalogAtom>,
}

#[derive(Debug, Clone)]
pub enum DatalogAtom {
    Positive {
        predicate: String,
        vars: Vec<String>,
    },
    Negated {
        predicate: String,
        vars: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StratificationVerdict {
    Stratified { num_strata: usize },
    Unstratifiable { cycle: Vec<String> },
}

pub fn check_stratification(rules: &[DatalogRule]) -> StratificationVerdict {
    let deps: Vec<(String, String, bool)> = rules
        .iter()
        .flat_map(|rule| {
            rule.body.iter().map(move |atom| match atom {
                DatalogAtom::Positive { predicate, .. } => {
                    (rule.head_predicate.clone(), predicate.clone(), false)
                }
                DatalogAtom::Negated { predicate, .. } => {
                    (rule.head_predicate.clone(), predicate.clone(), true)
                }
            })
        })
        .collect();

    let negated_edges: Vec<(&str, &str)> = deps
        .iter()
        .filter(|(_, _, neg)| *neg)
        .map(|(h, b, _)| (h.as_str(), b.as_str()))
        .collect();

    let positive_edges: BTreeSet<(&str, &str)> = deps
        .iter()
        .filter(|(_, _, neg)| !*neg)
        .map(|(h, b, _)| (h.as_str(), b.as_str()))
        .collect();

    let has_neg_cycle = negated_edges.iter().any(|&(head, body)| {
        positive_edges
            .iter()
            .any(|&(from, to)| from == body && to == head)
    });

    match has_neg_cycle {
        true => {
            let cycle: Vec<String> = negated_edges.iter().map(|(h, _)| h.to_string()).collect();
            StratificationVerdict::Unstratifiable { cycle }
        }
        false => {
            let predicates: BTreeSet<&str> = deps
                .iter()
                .flat_map(|(h, b, _)| vec![h.as_str(), b.as_str()])
                .collect();
            StratificationVerdict::Stratified {
                num_strata: predicates.len().max(1),
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct WindowSpec {
    pub partition_by: Vec<String>,
    pub order_by: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct WindowResult {
    pub original_tuple: SqlTuple,
    pub window_value: f64,
    pub partition_key: Vec<CellValue>,
    pub row_number_in_partition: usize,
}

pub fn window_row_number(relation: &SqlRelation, spec: &WindowSpec) -> Vec<WindowResult> {
    let partitions: BTreeMap<Vec<CellValue>, Vec<(usize, &SqlTuple)>> = relation
        .tuples
        .iter()
        .enumerate()
        .fold(BTreeMap::new(), |mut acc, (idx, tuple)| {
            let key: Vec<CellValue> = spec
                .partition_by
                .iter()
                .map(|col| tuple.get(col).cloned().unwrap_or(CellValue::Null))
                .collect();
            acc.entry(key).or_default().push((idx, tuple));
            acc
        });

    partitions
        .into_iter()
        .flat_map(|(partition_key, members)| {
            members
                .into_iter()
                .enumerate()
                .map(move |(row_num, (_idx, tuple))| WindowResult {
                    original_tuple: tuple.clone(),
                    window_value: (row_num + 1) as f64,
                    partition_key: partition_key.clone(),
                    row_number_in_partition: row_num + 1,
                })
        })
        .collect()
}

pub fn window_sum(
    relation: &SqlRelation,
    spec: &WindowSpec,
    sum_column: &str,
) -> Vec<WindowResult> {
    let partitions: BTreeMap<Vec<CellValue>, Vec<&SqlTuple>> =
        relation
            .tuples
            .iter()
            .fold(BTreeMap::new(), |mut acc, tuple| {
                let key: Vec<CellValue> = spec
                    .partition_by
                    .iter()
                    .map(|col| tuple.get(col).cloned().unwrap_or(CellValue::Null))
                    .collect();
                acc.entry(key).or_default().push(tuple);
                acc
            });

    partitions
        .into_iter()
        .flat_map(|(partition_key, members)| {
            let running: Vec<f64> = members
                .iter()
                .scan(0.0_f64, |acc, tuple| {
                    let val = match tuple.get(sum_column) {
                        Some(CellValue::Concrete(s)) => s.parse::<f64>().unwrap_or(0.0),
                        _ => 0.0,
                    };
                    *acc += val;
                    Some(*acc)
                })
                .collect();

            members
                .into_iter()
                .zip(running.into_iter())
                .enumerate()
                .map(move |(row_num, (tuple, sum))| WindowResult {
                    original_tuple: tuple.clone(),
                    window_value: sum,
                    partition_key: partition_key.clone(),
                    row_number_in_partition: row_num + 1,
                })
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct CommonTableExpression {
    pub name: String,
    pub definition: SqlRelation,
}

#[derive(Debug, Clone)]
pub struct CteEnvironment {
    pub ctes: BTreeMap<String, SqlRelation>,
}

impl CteEnvironment {
    pub fn resolve(&self, name: &str) -> Option<&SqlRelation> {
        self.ctes.get(name)
    }

    pub fn with_cte(self, cte: CommonTableExpression) -> Self {
        let mut ctes = self.ctes;
        ctes.insert(cte.name, cte.definition);
        CteEnvironment { ctes }
    }

    pub fn presheaf_count(&self) -> usize {
        self.ctes.len()
    }
}

pub fn empty_cte_env() -> CteEnvironment {
    CteEnvironment {
        ctes: BTreeMap::new(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MutationKind {
    Insert,
    Update,
    Delete,
}

#[derive(Debug, Clone)]
pub struct MutationResult {
    pub kind: MutationKind,
    pub before_cardinality: usize,
    pub after_cardinality: usize,
    pub rows_affected: usize,
}

pub fn insert(relation: &SqlRelation, new_tuples: &[SqlTuple]) -> (SqlRelation, MutationResult) {
    let before = relation.cardinality();
    let tuples: Vec<SqlTuple> = relation
        .tuples
        .iter()
        .chain(new_tuples.iter())
        .cloned()
        .collect();
    let result = SqlRelation {
        schema: relation.schema.clone(),
        tuples,
    };
    let after = result.cardinality();
    (
        result,
        MutationResult {
            kind: MutationKind::Insert,
            before_cardinality: before,
            after_cardinality: after,
            rows_affected: new_tuples.len(),
        },
    )
}

pub fn delete(
    relation: &SqlRelation,
    predicate: impl Fn(&SqlTuple) -> bool,
) -> (SqlRelation, MutationResult) {
    let before = relation.cardinality();
    let tuples: Vec<SqlTuple> = relation
        .tuples
        .iter()
        .filter(|t| !predicate(t))
        .cloned()
        .collect();
    let result = SqlRelation {
        schema: relation.schema.clone(),
        tuples,
    };
    let after = result.cardinality();
    (
        result,
        MutationResult {
            kind: MutationKind::Delete,
            before_cardinality: before,
            after_cardinality: after,
            rows_affected: before - after,
        },
    )
}

pub fn update(
    relation: &SqlRelation,
    predicate: impl Fn(&SqlTuple) -> bool,
    transform: impl Fn(&SqlTuple) -> SqlTuple,
) -> (SqlRelation, MutationResult) {
    let before = relation.cardinality();
    let mut affected = 0usize;
    let tuples: Vec<SqlTuple> = relation
        .tuples
        .iter()
        .map(|t| match predicate(t) {
            true => {
                affected += 1;
                transform(t)
            }
            false => t.clone(),
        })
        .collect();
    let result = SqlRelation {
        schema: relation.schema.clone(),
        tuples,
    };
    let after = result.cardinality();
    (
        result,
        MutationResult {
            kind: MutationKind::Update,
            before_cardinality: before,
            after_cardinality: after,
            rows_affected: affected,
        },
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MergeAction {
    UpdateMatched,
    InsertNotMatched,
    DeleteMatched,
}

pub fn merge_upsert(
    target: &SqlRelation,
    source: &SqlRelation,
    match_key: &str,
    update_fn: impl Fn(&SqlTuple, &SqlTuple) -> SqlTuple,
) -> (SqlRelation, usize, usize) {
    let target_keys: BTreeSet<CellValue> = target
        .tuples
        .iter()
        .filter_map(|t| t.get(match_key).cloned())
        .collect();

    let (matched_source, unmatched_source): (Vec<&SqlTuple>, Vec<&SqlTuple>) =
        source.tuples.iter().partition(|t| {
            t.get(match_key)
                .map(|k| target_keys.contains(k))
                .unwrap_or(false)
        });

    let updated_target: Vec<SqlTuple> = target
        .tuples
        .iter()
        .map(|target_row| {
            matched_source
                .iter()
                .find(|src| src.get(match_key) == target_row.get(match_key))
                .map(|src| update_fn(target_row, src))
                .unwrap_or_else(|| target_row.clone())
        })
        .collect();

    let mut result_tuples = updated_target;
    result_tuples.extend(unmatched_source.iter().map(|t| (*t).clone()));

    let result = SqlRelation {
        schema: target.schema.clone(),
        tuples: result_tuples,
    };

    (result, matched_source.len(), unmatched_source.len())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TriggerTiming {
    Before,
    After,
}

#[derive(Debug, Clone)]
pub struct TriggerSpec {
    pub name: String,
    pub timing: TriggerTiming,
    pub event: MutationKind,
}

#[derive(Debug, Clone)]
pub struct TriggerResult {
    pub trigger_name: String,
    pub timing: TriggerTiming,
    pub rows_processed: usize,
    pub transformation_applied: bool,
}

pub fn execute_trigger(
    trigger: &TriggerSpec,
    relation: &SqlRelation,
    transform: impl Fn(&SqlTuple) -> SqlTuple,
) -> (SqlRelation, TriggerResult) {
    let tuples: Vec<SqlTuple> = relation.tuples.iter().map(|t| transform(t)).collect();
    let rows = tuples.len();
    let result = SqlRelation {
        schema: relation.schema.clone(),
        tuples,
    };
    (
        result,
        TriggerResult {
            trigger_name: trigger.name.clone(),
            timing: trigger.timing.clone(),
            rows_processed: rows,
            transformation_applied: true,
        },
    )
}

#[derive(Debug, Clone)]
pub struct ViewDefinition {
    pub name: String,
    pub base_relation: SqlRelation,
    pub projection_columns: Vec<String>,
    pub is_materialized: bool,
}

pub fn materialize_view(view: &ViewDefinition) -> SqlRelation {
    let attr_set: BTreeSet<&String> = view.projection_columns.iter().collect();
    let tuples: Vec<SqlTuple> = view
        .base_relation
        .tuples
        .iter()
        .map(|t| {
            t.iter()
                .filter(|(k, _)| attr_set.contains(k))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect()
        })
        .collect();
    SqlRelation {
        schema: view.projection_columns.clone(),
        tuples,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstraintKind {
    PrimaryKey { columns: Vec<String> },
    Unique { columns: Vec<String> },
    ForeignKey {
        columns: Vec<String>,
        references_table: String,
        references_columns: Vec<String>,
    },
    Check { description: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstraintVerdict {
    Satisfied,
    Violated { reason: String },
}

pub fn verify_primary_key(relation: &SqlRelation, pk_columns: &[String]) -> ConstraintVerdict {
    let has_null = relation.tuples.iter().any(|t| {
        pk_columns.iter().any(|col| {
            t.get(col)
                .map(|v| matches!(v, CellValue::Null))
                .unwrap_or(true)
        })
    });

    match has_null {
        true => ConstraintVerdict::Violated {
            reason: "PRIMARY KEY contains NULL — violates equalizer condition".into(),
        },
        false => {
            let keys: Vec<Vec<&CellValue>> = relation
                .tuples
                .iter()
                .map(|t| pk_columns.iter().filter_map(|col| t.get(col)).collect())
                .collect();
            let unique_keys: BTreeSet<Vec<&CellValue>> = keys.iter().cloned().collect();
            match keys.len() == unique_keys.len() {
                true => ConstraintVerdict::Satisfied,
                false => ConstraintVerdict::Violated {
                    reason: "PRIMARY KEY duplicate — equalizer uniqueness violated".into(),
                },
            }
        }
    }
}

pub fn verify_foreign_key(
    child: &SqlRelation,
    parent: &SqlRelation,
    fk_columns: &[String],
    pk_columns: &[String],
) -> ConstraintVerdict {
    let parent_keys: BTreeSet<Vec<CellValue>> = parent
        .tuples
        .iter()
        .map(|t| {
            pk_columns
                .iter()
                .map(|col| t.get(col).cloned().unwrap_or(CellValue::Null))
                .collect()
        })
        .collect();

    let all_present = child.tuples.iter().all(|t| {
        let child_key: Vec<CellValue> = fk_columns
            .iter()
            .map(|col| t.get(col).cloned().unwrap_or(CellValue::Null))
            .collect();
        child_key.iter().all(|v| matches!(v, CellValue::Null)) || parent_keys.contains(&child_key)
    });

    match all_present {
        true => ConstraintVerdict::Satisfied,
        false => ConstraintVerdict::Violated {
            reason: "FOREIGN KEY references non-existent parent — pullback fails".into(),
        },
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum IsolationLevel {
    ReadUncommitted,
    ReadCommitted,
    RepeatableRead,
    Serializable,
}

#[derive(Debug, Clone)]
pub struct IsolationAnalysis {
    pub level: IsolationLevel,
    pub prevents_dirty_read: bool,
    pub prevents_non_repeatable_read: bool,
    pub prevents_phantom_read: bool,
    pub sheaf_condition: String,
}

pub fn analyze_isolation(level: &IsolationLevel) -> IsolationAnalysis {
    match level {
        IsolationLevel::ReadUncommitted => IsolationAnalysis {
            level: level.clone(),
            prevents_dirty_read: false,
            prevents_non_repeatable_read: false,
            prevents_phantom_read: false,
            sheaf_condition: "None — presheaf only, no gluing".into(),
        },
        IsolationLevel::ReadCommitted => IsolationAnalysis {
            level: level.clone(),
            prevents_dirty_read: true,
            prevents_non_repeatable_read: false,
            prevents_phantom_read: false,
            sheaf_condition: "Stalk consistency — each stalk reads committed data".into(),
        },
        IsolationLevel::RepeatableRead => IsolationAnalysis {
            level: level.clone(),
            prevents_dirty_read: true,
            prevents_non_repeatable_read: true,
            prevents_phantom_read: false,
            sheaf_condition: "Local section consistency — sections are stable within transaction"
                .into(),
        },
        IsolationLevel::Serializable => IsolationAnalysis {
            level: level.clone(),
            prevents_dirty_read: true,
            prevents_non_repeatable_read: true,
            prevents_phantom_read: true,
            sheaf_condition: "Global section consistency — full sheaf condition".into(),
        },
    }
}

pub fn isolation_hierarchy_holds() -> bool {
    IsolationLevel::ReadUncommitted < IsolationLevel::ReadCommitted
        && IsolationLevel::ReadCommitted < IsolationLevel::RepeatableRead
        && IsolationLevel::RepeatableRead < IsolationLevel::Serializable
}

#[derive(Debug, Clone)]
pub struct VersionedTuple {
    pub tuple: SqlTuple,
    pub version: u64,
    pub created_at: u64,
    pub expired_at: Option<u64>,
}

#[derive(Debug, Clone)]
pub struct Snapshot {
    pub timestamp: u64,
    pub visible_tuples: Vec<SqlTuple>,
}

pub fn mvcc_snapshot(versions: &[VersionedTuple], snapshot_time: u64) -> Snapshot {
    let visible: Vec<SqlTuple> = versions
        .iter()
        .filter(|v| {
            v.created_at <= snapshot_time
                && v.expired_at.map(|exp| exp > snapshot_time).unwrap_or(true)
        })
        .map(|v| v.tuple.clone())
        .collect();

    Snapshot {
        timestamp: snapshot_time,
        visible_tuples: visible,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanOperator {
    SeqScan { table: String },
    IndexScan { table: String, index: String },
    NestedLoop,
    HashJoin { build_side: String },
    MergeJoin,
    Sort { columns: Vec<String> },
    HashAggregate { group_by: Vec<String> },
    Filter { description: String },
    Materialize,
}

#[derive(Debug, Clone)]
pub struct PlanNode {
    pub operator: PlanOperator,
    pub children: Vec<PlanNode>,
    pub estimated_rows: usize,
    pub estimated_cost: f64,
}

pub fn plan_depth(node: &PlanNode) -> usize {
    match node.children.is_empty() {
        true => 1,
        false => {
            1 + node
                .children
                .iter()
                .map(|c| plan_depth(c))
                .max()
                .unwrap_or(0)
        }
    }
}

pub fn plan_total_cost(node: &PlanNode) -> f64 {
    node.estimated_cost
        + node
            .children
            .iter()
            .map(|c| plan_total_cost(c))
            .sum::<f64>()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PushdownVerdict {
    PushLeft,
    PushRight,
    NoPush,
}

pub fn predicate_pushdown(
    predicate_columns: &BTreeSet<String>,
    left_schema: &BTreeSet<String>,
    right_schema: &BTreeSet<String>,
) -> PushdownVerdict {
    let refs_left = predicate_columns.is_subset(left_schema);
    let refs_right = predicate_columns.is_subset(right_schema);

    match (refs_left, refs_right) {
        (true, false) => PushdownVerdict::PushLeft,
        (false, true) => PushdownVerdict::PushRight,
        _ => PushdownVerdict::NoPush,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_tuple(pairs: &[(&str, &str)]) -> SqlTuple {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), CellValue::Concrete(v.to_string())))
            .collect()
    }

    fn test_relation() -> SqlRelation {
        SqlRelation {
            schema: vec!["id".into(), "name".into(), "amount".into()],
            tuples: vec![
                make_tuple(&[("id", "1"), ("name", "Alice"), ("amount", "100")]),
                make_tuple(&[("id", "2"), ("name", "Bob"), ("amount", "200")]),
                make_tuple(&[("id", "3"), ("name", "Carol"), ("amount", "150")]),
            ],
        }
    }

    #[test]
    fn test_fd_satisfaction() {
        let rel = test_relation();
        let fd = FunctionalDependency {
            lhs: ["id".into()].into_iter().collect(),
            rhs: ["name".into()].into_iter().collect(),
        };
        assert!(
            fd_satisfied(&rel, &fd),
            "id → name holds (each id has unique name)"
        );
    }

    #[test]
    fn test_fd_violation() {
        let rel = SqlRelation {
            schema: vec!["id".into(), "name".into()],
            tuples: vec![
                make_tuple(&[("id", "1"), ("name", "Alice")]),
                make_tuple(&[("id", "1"), ("name", "Bob")]),
            ],
        };
        let fd = FunctionalDependency {
            lhs: ["id".into()].into_iter().collect(),
            rhs: ["name".into()].into_iter().collect(),
        };
        assert!(
            !fd_satisfied(&rel, &fd),
            "id → name violated (id=1 maps two names)"
        );
    }

    #[test]
    fn test_stratifiable_program() {
        let rules = vec![DatalogRule {
            head_predicate: "path".into(),
            head_vars: vec!["X".into(), "Y".into()],
            body: vec![DatalogAtom::Positive {
                predicate: "edge".into(),
                vars: vec!["X".into(), "Y".into()],
            }],
        }];
        match check_stratification(&rules) {
            StratificationVerdict::Stratified { num_strata } => {
                assert!(num_strata >= 1);
            }
            other => panic!("Expected Stratified, got {:?}", other),
        }
    }

    #[test]
    fn test_window_row_number() {
        let rel = test_relation();
        let spec = WindowSpec {
            partition_by: vec![],
            order_by: vec!["id".into()],
        };
        let results = window_row_number(&rel, &spec);
        assert_eq!(results.len(), 3);
        assert_eq!(results[0].row_number_in_partition, 1);
        assert_eq!(results[1].row_number_in_partition, 2);
        assert_eq!(results[2].row_number_in_partition, 3);
    }

    #[test]
    fn test_window_sum_running() {
        let rel = test_relation();
        let spec = WindowSpec {
            partition_by: vec![],
            order_by: vec!["id".into()],
        };
        let results = window_sum(&rel, &spec, "amount");
        assert_eq!(results.len(), 3);
        assert!((results[0].window_value - 100.0).abs() < 1e-6);
        assert!((results[1].window_value - 300.0).abs() < 1e-6); // 100 + 200
        assert!((results[2].window_value - 450.0).abs() < 1e-6); // 100 + 200 + 150
    }

    #[test]
    fn test_cte_resolution() {
        let env = empty_cte_env().with_cte(CommonTableExpression {
            name: "active_users".into(),
            definition: test_relation(),
        });
        assert_eq!(env.presheaf_count(), 1);
        assert!(env.resolve("active_users").is_some());
        assert!(env.resolve("nonexistent").is_none());
    }

    #[test]
    fn test_insert_section_extension() {
        let rel = test_relation();
        let new = vec![make_tuple(&[
            ("id", "4"),
            ("name", "Dave"),
            ("amount", "300"),
        ])];
        let (result, mr) = insert(&rel, &new);
        assert_eq!(mr.kind, MutationKind::Insert);
        assert_eq!(mr.before_cardinality, 3);
        assert_eq!(mr.after_cardinality, 4);
        assert_eq!(result.cardinality(), 4);
    }

    #[test]
    fn test_delete_section_restriction() {
        let rel = test_relation();
        let (result, mr) = delete(&rel, |t| {
            t.get("name") == Some(&CellValue::Concrete("Bob".into()))
        });
        assert_eq!(mr.kind, MutationKind::Delete);
        assert_eq!(mr.rows_affected, 1);
        assert_eq!(result.cardinality(), 2);
    }

    #[test]
    fn test_merge_upsert() {
        let target = test_relation();
        let source = SqlRelation {
            schema: vec!["id".into(), "name".into(), "amount".into()],
            tuples: vec![
                make_tuple(&[("id", "2"), ("name", "Bob"), ("amount", "999")]),
                make_tuple(&[("id", "4"), ("name", "Dave"), ("amount", "400")]),
            ],
        };
        let (result, matched, unmatched) =
            merge_upsert(&target, &source, "id", |_target_row, source_row| {
                source_row.clone()
            });
        assert_eq!(matched, 1, "Bob is matched");
        assert_eq!(unmatched, 1, "Dave is unmatched (inserted)");
        assert_eq!(result.cardinality(), 4); // 3 original + 1 new
    }

    #[test]
    fn test_pk_satisfied() {
        let rel = test_relation();
        assert_eq!(
            verify_primary_key(&rel, &["id".into()]),
            ConstraintVerdict::Satisfied
        );
    }

    #[test]
    fn test_pk_violated_duplicate() {
        let rel = SqlRelation {
            schema: vec!["id".into(), "name".into()],
            tuples: vec![
                make_tuple(&[("id", "1"), ("name", "Alice")]),
                make_tuple(&[("id", "1"), ("name", "Bob")]),
            ],
        };
        assert!(matches!(
            verify_primary_key(&rel, &["id".into()]),
            ConstraintVerdict::Violated { .. }
        ));
    }

    #[test]
    fn test_fk_satisfied() {
        let parent = test_relation();
        let child = SqlRelation {
            schema: vec!["order_id".into(), "user_id".into()],
            tuples: vec![
                make_tuple(&[("order_id", "100"), ("user_id", "1")]),
                make_tuple(&[("order_id", "101"), ("user_id", "2")]),
            ],
        };
        assert_eq!(
            verify_foreign_key(&child, &parent, &["user_id".into()], &["id".into()]),
            ConstraintVerdict::Satisfied
        );
    }

    #[test]
    fn test_fk_violated() {
        let parent = test_relation();
        let child = SqlRelation {
            schema: vec!["order_id".into(), "user_id".into()],
            tuples: vec![make_tuple(&[("order_id", "100"), ("user_id", "999")])],
        };
        assert!(matches!(
            verify_foreign_key(&child, &parent, &["user_id".into()], &["id".into()]),
            ConstraintVerdict::Violated { .. }
        ));
    }

    #[test]
    fn test_isolation_hierarchy() {
        assert!(isolation_hierarchy_holds());
    }

    #[test]
    fn test_serializable_prevents_all() {
        let analysis = analyze_isolation(&IsolationLevel::Serializable);
        assert!(analysis.prevents_dirty_read);
        assert!(analysis.prevents_non_repeatable_read);
        assert!(analysis.prevents_phantom_read);
    }

    #[test]
    fn test_read_uncommitted_prevents_nothing() {
        let analysis = analyze_isolation(&IsolationLevel::ReadUncommitted);
        assert!(!analysis.prevents_dirty_read);
    }

    #[test]
    fn test_mvcc_snapshot() {
        let versions = vec![
            VersionedTuple {
                tuple: make_tuple(&[("id", "1"), ("val", "old")]),
                version: 1,
                created_at: 10,
                expired_at: Some(20),
            },
            VersionedTuple {
                tuple: make_tuple(&[("id", "1"), ("val", "new")]),
                version: 2,
                created_at: 20,
                expired_at: None,
            },
        ];
        let snap_15 = mvcc_snapshot(&versions, 15);
        assert_eq!(snap_15.visible_tuples.len(), 1);
        assert_eq!(
            snap_15.visible_tuples[0].get("val"),
            Some(&CellValue::Concrete("old".into()))
        );

        let snap_25 = mvcc_snapshot(&versions, 25);
        assert_eq!(snap_25.visible_tuples.len(), 1);
        assert_eq!(
            snap_25.visible_tuples[0].get("val"),
            Some(&CellValue::Concrete("new".into()))
        );
    }

    #[test]
    fn test_plan_depth() {
        let plan = PlanNode {
            operator: PlanOperator::HashJoin {
                build_side: "orders".into(),
            },
            estimated_rows: 1000,
            estimated_cost: 50.0,
            children: vec![
                PlanNode {
                    operator: PlanOperator::SeqScan {
                        table: "users".into(),
                    },
                    estimated_rows: 100,
                    estimated_cost: 10.0,
                    children: vec![],
                },
                PlanNode {
                    operator: PlanOperator::IndexScan {
                        table: "orders".into(),
                        index: "idx_user_id".into(),
                    },
                    estimated_rows: 500,
                    estimated_cost: 20.0,
                    children: vec![],
                },
            ],
        };
        assert_eq!(plan_depth(&plan), 2);
        assert!((plan_total_cost(&plan) - 80.0).abs() < 1e-6);
    }

    #[test]
    fn test_pushdown_left() {
        let pred_cols: BTreeSet<String> = ["name".into()].into_iter().collect();
        let left: BTreeSet<String> = ["id".into(), "name".into()].into_iter().collect();
        let right: BTreeSet<String> = ["order_id".into(), "amount".into()].into_iter().collect();
        assert_eq!(
            predicate_pushdown(&pred_cols, &left, &right),
            PushdownVerdict::PushLeft
        );
    }

    #[test]
    fn test_pushdown_no_push() {
        let pred_cols: BTreeSet<String> = ["name".into(), "amount".into()].into_iter().collect();
        let left: BTreeSet<String> = ["id".into(), "name".into()].into_iter().collect();
        let right: BTreeSet<String> = ["order_id".into(), "amount".into()].into_iter().collect();
        assert_eq!(
            predicate_pushdown(&pred_cols, &left, &right),
            PushdownVerdict::NoPush
        );
    }
}
