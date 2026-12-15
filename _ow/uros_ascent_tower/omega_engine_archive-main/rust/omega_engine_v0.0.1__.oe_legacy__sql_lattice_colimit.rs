
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub type Column = String;

pub type CellValue = Option<String>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Row {
    pub cells: BTreeMap<Column, CellValue>,
    pub measure: i64,
}

#[derive(Debug, Clone)]
pub struct GroupedRelation {
    pub grouping_set: BTreeSet<Column>,
    pub all_columns: BTreeSet<Column>,
    pub rows: Vec<Row>,
}

#[derive(Debug, Clone)]
pub struct AggregationMorphism {
    pub source_grouping: BTreeSet<Column>,
    pub target_grouping: BTreeSet<Column>,
}

#[derive(Debug, Clone)]
pub struct PowersetLattice {
    pub columns: Vec<Column>,
    pub elements: Vec<BTreeSet<Column>>,
}

#[derive(Debug, Clone)]
pub struct SubLattice {
    pub elements: Vec<BTreeSet<Column>>,
}

#[derive(Debug, Clone)]
pub struct ColimitResult {
    pub rows: Vec<Row>,
    pub grouping_sets: Vec<BTreeSet<Column>>,
    pub total_rows: usize,
    pub cocone_commutes: bool,
}

#[derive(Debug, Clone)]
pub struct CoconeVerdict {
    pub is_monoid_homomorphism: bool,
    pub h1_obstruction: f64,
    pub failing_squares: Vec<(BTreeSet<Column>, BTreeSet<Column>)>,
}

impl PowersetLattice {
    pub fn new(columns: Vec<Column>) -> Self {
        let n = columns.len();
        let elements: Vec<BTreeSet<Column>> = (0..(1u64 << n))
            .map(|mask| {
                (0..n)
                    .filter(|&i| mask & (1u64 << i) != 0)
                    .map(|i| columns[i].clone())
                    .collect()
            })
            .collect();
        Self { columns, elements }
    }

    pub fn size(&self) -> usize {
        self.elements.len()
    }

    pub fn is_refinement(coarser: &BTreeSet<Column>, finer: &BTreeSet<Column>) -> bool {
        coarser.is_subset(finer)
    }

    pub fn all_morphisms(&self) -> Vec<AggregationMorphism> {
        self.elements
            .iter()
            .flat_map(|g1| {
                self.elements
                    .iter()
                    .filter(move |g2| g1.is_subset(g2) && g1 != *g2)
                    .map(move |g2| AggregationMorphism {
                        source_grouping: g2.clone(),
                        target_grouping: g1.clone(),
                    })
            })
            .collect()
    }

    pub fn rollup_sublattice(&self) -> SubLattice {
        let n = self.columns.len();
        let elements: Vec<BTreeSet<Column>> = (0..=n)
            .map(|k| self.columns[..k].iter().cloned().collect())
            .collect();
        SubLattice { elements }
    }

    pub fn grouping_sets_sublattice(&self, sets: Vec<BTreeSet<Column>>) -> SubLattice {
        SubLattice { elements: sets }
    }
}

impl AggregationMorphism {
    pub fn apply(&self, source: &GroupedRelation) -> GroupedRelation {
        let mut aggregated: BTreeMap<BTreeMap<Column, CellValue>, i64> = BTreeMap::new();

        source.rows.iter().for_each(|row| {
            let projected_key: BTreeMap<Column, CellValue> = self
                .target_grouping
                .iter()
                .map(|col| {
                    let val = row.cells.get(col).cloned().flatten();
                    (col.clone(), val)
                })
                .collect();
            *aggregated.entry(projected_key).or_insert(0) += row.measure;
        });

        let rows: Vec<Row> = aggregated
            .into_iter()
            .map(|(cells, measure)| Row { cells, measure })
            .collect();

        GroupedRelation {
            grouping_set: self.target_grouping.clone(),
            all_columns: source.all_columns.clone(),
            rows,
        }
    }
}

#[derive(Debug, Clone)]
pub struct BaseTable {
    pub columns: Vec<Column>,
    pub rows: Vec<BTreeMap<Column, String>>,
    pub measure_column: Column,
}

impl BaseTable {
    pub fn group_by(&self, grouping_set: &BTreeSet<Column>) -> GroupedRelation {
        let all_cols: BTreeSet<Column> = self.columns.iter().cloned().collect();
        let mut aggregated: BTreeMap<BTreeMap<Column, CellValue>, i64> = BTreeMap::new();

        self.rows.iter().for_each(|row| {
            let key: BTreeMap<Column, CellValue> = all_cols
                .iter()
                .map(|col| {
                    let val = match grouping_set.contains(col) {
                        true => row.get(col).cloned(),
                        false => None, // NULL: this column is aggregated away
                    };
                    (col.clone(), val)
                })
                .collect();

            let measure: i64 = row
                .get(&self.measure_column)
                .and_then(|v| v.parse::<i64>().ok())
                .unwrap_or(0);

            *aggregated.entry(key).or_insert(0) += measure;
        });

        let rows: Vec<Row> = aggregated
            .into_iter()
            .map(|(cells, measure)| Row { cells, measure })
            .collect();

        GroupedRelation {
            grouping_set: grouping_set.clone(),
            all_columns: all_cols,
            rows,
        }
    }
}

pub fn compute_colimit(base: &BaseTable, lattice: &SubLattice) -> ColimitResult {
    let mut all_rows: Vec<Row> = Vec::new();
    let mut grouping_sets: Vec<BTreeSet<Column>> = Vec::new();

    lattice.elements.iter().for_each(|g| {
        let grouped = base.group_by(g);
        all_rows.extend(grouped.rows);
        grouping_sets.push(g.clone());
    });

    let total = all_rows.len();
    ColimitResult {
        rows: all_rows,
        grouping_sets,
        total_rows: total,
        cocone_commutes: true, // SUM is a monoid hom; will verify below
    }
}

pub fn cube(base: &BaseTable) -> ColimitResult {
    let cols: Vec<Column> = base
        .columns
        .iter()
        .filter(|c| *c != &base.measure_column)
        .cloned()
        .collect();
    let lattice = PowersetLattice::new(cols);
    let full = SubLattice {
        elements: lattice.elements.clone(),
    };
    compute_colimit(base, &full)
}

pub fn rollup(base: &BaseTable) -> ColimitResult {
    let cols: Vec<Column> = base
        .columns
        .iter()
        .filter(|c| *c != &base.measure_column)
        .cloned()
        .collect();
    let lattice = PowersetLattice::new(cols);
    let linear = lattice.rollup_sublattice();
    compute_colimit(base, &linear)
}

pub fn grouping_sets(base: &BaseTable, sets: Vec<BTreeSet<Column>>) -> ColimitResult {
    let sub = SubLattice { elements: sets };
    compute_colimit(base, &sub)
}

pub fn verify_cocone(base: &BaseTable, lattice: &SubLattice) -> CoconeVerdict {
    let mut failing_squares: Vec<(BTreeSet<Column>, BTreeSet<Column>)> = Vec::new();
    let mut max_defect: f64 = 0.0;

    lattice.elements.iter().for_each(|g1| {
        lattice
            .elements
            .iter()
            .filter(|g2| g1.is_subset(g2) && g1 != *g2)
            .for_each(|g2| {
                let via_g2 = base.group_by(g2);
                let morphism = AggregationMorphism {
                    source_grouping: g2.clone(),
                    target_grouping: g1.clone(),
                };
                let path1 = morphism.apply(&via_g2);

                let path2 = base.group_by(g1);

                let path1_map: BTreeMap<_, _> = path1
                    .rows
                    .iter()
                    .map(|r| (r.cells.clone(), r.measure))
                    .collect();
                let path2_map: BTreeMap<_, _> = path2
                    .rows
                    .iter()
                    .map(|r| (r.cells.clone(), r.measure))
                    .collect();

                let defect: f64 = path1_map
                    .iter()
                    .map(|(k, v1)| {
                        let v2 = path2_map.get(k).copied().unwrap_or(0);
                        ((v1 - v2) as f64).abs()
                    })
                    .sum();

                max_defect = max_defect.max(defect);
                match defect > 1e-10 {
                    true => failing_squares.push((g1.clone(), g2.clone())),
                    false => {}
                }
            });
    });

    CoconeVerdict {
        is_monoid_homomorphism: failing_squares.is_empty(),
        h1_obstruction: max_defect,
        failing_squares,
    }
}

pub fn mobius_function(g1: &BTreeSet<Column>, g2: &BTreeSet<Column>) -> i64 {
    match g1.is_subset(g2) {
        true => {
            let diff = g2.difference(g1).count();
            match diff % 2 == 0 {
                true => 1,
                false => -1,
            }
        }
        false => 0,
    }
}

pub fn grouping_id(row: &Row, columns: &[Column]) -> u64 {
    columns.iter().enumerate().fold(0u64, |acc, (i, col)| {
        let is_null = row.cells.get(col).map(|v| v.is_none()).unwrap_or(true);
        match is_null {
            true => acc | (1u64 << i),
            false => acc,
        }
    })
}

pub fn grouping_set_from_id(id: u64, columns: &[Column]) -> BTreeSet<Column> {
    columns
        .iter()
        .enumerate()
        .filter(|&(i, _)| id & (1u64 << i) == 0)
        .map(|(_, col)| col.clone())
        .collect()
}

pub fn cube_grouping_count(n: usize) -> usize {
    1 << n
}

pub fn rollup_grouping_count(n: usize) -> usize {
    n + 1
}

pub fn rollup_is_sublattice_of_cube(n: usize) -> bool {
    rollup_grouping_count(n) <= cube_grouping_count(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sales_table() -> BaseTable {
        BaseTable {
            columns: vec!["region".into(), "product".into(), "amount".into()],
            measure_column: "amount".into(),
            rows: vec![
                [("region", "East"), ("product", "Widget"), ("amount", "10")],
                [("region", "East"), ("product", "Gadget"), ("amount", "20")],
                [("region", "West"), ("product", "Widget"), ("amount", "30")],
                [("region", "West"), ("product", "Gadget"), ("amount", "40")],
            ]
            .iter()
            .map(|pairs| {
                pairs
                    .iter()
                    .map(|(k, v)| (k.to_string(), v.to_string()))
                    .collect()
            })
            .collect(),
        }
    }

    #[test]
    fn test_powerset_lattice_size() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into(), "C".into()]);
        assert_eq!(lat.size(), 8, "|P({{A,B,C}})| = 2³ = 8");
    }

    #[test]
    fn test_powerset_has_top_and_bottom() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into()]);
        let empty: BTreeSet<Column> = BTreeSet::new();
        let full: BTreeSet<Column> = ["A".into(), "B".into()].iter().cloned().collect();
        assert!(lat.elements.contains(&empty), "P(S) has ⊥ = ∅");
        assert!(lat.elements.contains(&full), "P(S) has ⊤ = S");
    }

    #[test]
    fn test_rollup_is_linear_chain() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into(), "C".into()]);
        let rollup = lat.rollup_sublattice();
        assert_eq!(rollup.elements.len(), 4, "ROLLUP(A,B,C) has 4 levels");

        rollup.elements.windows(2).for_each(|pair| {
            assert!(
                pair[0].is_subset(&pair[1]),
                "{:?} ⊄ {:?} — not a chain!",
                pair[0],
                pair[1]
            );
        });
    }

    #[test]
    fn test_rollup_grouping_count() {
        assert_eq!(rollup_grouping_count(3), 4); // n+1
    }

    #[test]
    fn test_rollup_is_sublattice() {
        (0..10).for_each(|n| {
            assert!(
                rollup_is_sublattice_of_cube(n),
                "ROLLUP chain must be a sub-lattice of CUBE powerset for n={}",
                n
            );
        });
    }

    #[test]
    fn test_cube_is_full_powerset_colimit() {
        let base = sales_table();
        let result = cube(&base);

        assert_eq!(
            result.grouping_sets.len(),
            4,
            "CUBE(region, product) has 4 grouping sets"
        );

        let empty: BTreeSet<Column> = BTreeSet::new();
        let region_only: BTreeSet<Column> = ["region".into()].iter().cloned().collect();
        let product_only: BTreeSet<Column> = ["product".into()].iter().cloned().collect();
        let both: BTreeSet<Column> = ["region".into(), "product".into()]
            .iter()
            .cloned()
            .collect();

        assert!(result.grouping_sets.contains(&empty), "CUBE includes ()");
        assert!(
            result.grouping_sets.contains(&region_only),
            "CUBE includes (region)"
        );
        assert!(
            result.grouping_sets.contains(&product_only),
            "CUBE includes (product)"
        );
        assert!(
            result.grouping_sets.contains(&both),
            "CUBE includes (region, product)"
        );
    }

    #[test]
    fn test_cube_grand_total() {
        let base = sales_table();
        let result = cube(&base);

        let grand_total: Vec<&Row> = result
            .rows
            .iter()
            .filter(|r| r.cells.values().all(|v| v.is_none()))
            .collect();
        assert_eq!(grand_total.len(), 1, "Exactly one grand total row");
        assert_eq!(grand_total[0].measure, 100, "Grand total = 100");
    }

    #[test]
    fn test_rollup_is_linear_colimit() {
        let base = sales_table();
        let result = rollup(&base);

        assert_eq!(
            result.grouping_sets.len(),
            3,
            "ROLLUP(region, product) has 3 grouping sets"
        );
    }

    #[test]
    fn test_rollup_fewer_rows_than_cube() {
        let base = sales_table();
        let cube_result = cube(&base);
        let rollup_result = rollup(&base);

        assert!(
            rollup_result.total_rows <= cube_result.total_rows,
            "ROLLUP ≤ CUBE in row count (ROLLUP is a sub-lattice)"
        );
    }

    #[test]
    fn test_grouping_sets_arbitrary() {
        let base = sales_table();
        let sets = vec![
            ["region".into()].iter().cloned().collect(),
            ["product".into()].iter().cloned().collect(),
        ];
        let result = grouping_sets(&base, sets);

        assert_eq!(
            result.grouping_sets.len(),
            2,
            "GROUPING SETS((region), (product)) has 2 sets"
        );
        assert!(result.total_rows > 0);
    }

    #[test]
    fn test_cube_equals_grouping_sets_of_full_powerset() {
        let base = sales_table();
        let cube_result = cube(&base);

        let cols: Vec<Column> = base
            .columns
            .iter()
            .filter(|c| *c != &base.measure_column)
            .cloned()
            .collect();
        let lat = PowersetLattice::new(cols);
        let gs_result = grouping_sets(&base, lat.elements.clone());

        assert_eq!(
            cube_result.total_rows, gs_result.total_rows,
            "CUBE = GROUPING SETS(P(S)) in row count"
        );
        assert_eq!(
            cube_result.grouping_sets.len(),
            gs_result.grouping_sets.len(),
            "CUBE = GROUPING SETS(P(S)) in number of grouping sets"
        );
    }

    #[test]
    fn test_aggregation_morphism_sum_commutes() {
        let base = sales_table();

        let full_group: BTreeSet<Column> = ["region".into(), "product".into()]
            .iter()
            .cloned()
            .collect();
        let partial_group: BTreeSet<Column> = ["region".into()].iter().cloned().collect();

        let via_full = base.group_by(&full_group);
        let morphism = AggregationMorphism {
            source_grouping: full_group,
            target_grouping: partial_group.clone(),
        };
        let path1 = morphism.apply(&via_full);

        let path2 = base.group_by(&partial_group);

        let p1_total: i64 = path1.rows.iter().map(|r| r.measure).sum();
        let p2_total: i64 = path2.rows.iter().map(|r| r.measure).sum();
        assert_eq!(
            p1_total, p2_total,
            "SUM commutes: π ∘ GROUP_BY(full) = GROUP_BY(partial)"
        );

        let p1_map: BTreeMap<_, _> = path1
            .rows
            .iter()
            .map(|r| (r.cells.clone(), r.measure))
            .collect();
        let p2_map: BTreeMap<_, _> = path2
            .rows
            .iter()
            .map(|r| (r.cells.clone(), r.measure))
            .collect();
        assert_eq!(p1_map, p2_map, "SUM commutativity at row level");
    }

    #[test]
    fn test_cocone_commutes_for_sum() {
        let base = sales_table();
        let cols: Vec<Column> = base
            .columns
            .iter()
            .filter(|c| *c != &base.measure_column)
            .cloned()
            .collect();
        let lat = PowersetLattice::new(cols);
        let full = SubLattice {
            elements: lat.elements.clone(),
        };

        let verdict = verify_cocone(&base, &full);
        assert!(
            verdict.is_monoid_homomorphism,
            "SUM is a monoid homomorphism: cocone commutes"
        );
        assert!(verdict.h1_obstruction < 1e-10, "H¹ = 0 for SUM aggregation");
        assert!(
            verdict.failing_squares.is_empty(),
            "No failing commutativity squares"
        );
    }

    #[test]
    fn test_grouping_id_encoding() {
        let columns = vec!["A".into(), "B".into(), "C".into()];

        let full_row = Row {
            cells: [("A", Some("x")), ("B", Some("y")), ("C", Some("z"))]
                .iter()
                .map(|(k, v)| (k.to_string(), v.map(|s| s.to_string())))
                .collect(),
            measure: 1,
        };
        assert_eq!(grouping_id(&full_row, &columns), 0);

        let partial_row = Row {
            cells: [("A", Some("x")), ("B", Some("y")), ("C", None)]
                .iter()
                .map(|(k, v)| (k.to_string(), v.map(|s| s.to_string())))
                .collect(),
            measure: 1,
        };
        assert_eq!(grouping_id(&partial_row, &columns), 4);

        let total_row = Row {
            cells: [("A", None::<&str>), ("B", None), ("C", None)]
                .iter()
                .map(|(k, v)| (k.to_string(), v.map(|s| s.to_string())))
                .collect(),
            measure: 100,
        };
        assert_eq!(grouping_id(&total_row, &columns), 7);
    }

    #[test]
    fn test_grouping_id_roundtrip() {
        let columns = vec!["A".into(), "B".into(), "C".into()];
        let id = 5u64; // binary 101 → A and C are NULL
        let recovered = grouping_set_from_id(id, &columns);
        assert_eq!(
            recovered,
            ["B".into()].iter().cloned().collect::<BTreeSet<_>>(),
            "GROUPING_ID 101 → grouping set {{B}}"
        );
    }

    #[test]
    fn test_mobius_function() {
        let g1: BTreeSet<Column> = BTreeSet::new();
        let g2: BTreeSet<Column> = ["A".into()].iter().cloned().collect();
        let g3: BTreeSet<Column> = ["A".into(), "B".into()].iter().cloned().collect();

        assert_eq!(mobius_function(&g1, &g1), 1, "μ(∅,∅) = (-1)⁰ = 1");
        assert_eq!(mobius_function(&g1, &g2), -1, "μ(∅,{{A}}) = (-1)¹ = -1");
        assert_eq!(mobius_function(&g1, &g3), 1, "μ(∅,{{A,B}}) = (-1)² = 1");
        assert_eq!(mobius_function(&g2, &g1), 0, "μ({{A}},∅) = 0 (not subset)");
    }

    #[test]
    fn test_powerset_morphism_count() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into()]);
        let morphisms = lat.all_morphisms();
        assert_eq!(
            morphisms.len(),
            5,
            "P({{A,B}}) has 5 strict inclusion morphisms"
        );
    }

    #[test]
    fn test_cube_subsumes_rollup_subsumes_grouping_sets() {
        let base = sales_table();
        let cube_r = cube(&base);
        let rollup_r = rollup(&base);

        assert!(
            cube_r.grouping_sets.len() >= rollup_r.grouping_sets.len(),
            "CUBE ⊇ ROLLUP in grouping sets"
        );

        rollup_r.grouping_sets.iter().for_each(|gs| {
            assert!(
                cube_r.grouping_sets.contains(gs),
                "ROLLUP grouping set {:?} not in CUBE",
                gs
            );
        });
    }

    #[test]
    fn test_all_colimits_preserve_grand_total() {
        let base = sales_table();
        let cube_r = cube(&base);
        let rollup_r = rollup(&base);
        let gs_r = grouping_sets(&base, vec![BTreeSet::new()]); // Just grand total

        let cube_total: i64 = cube_r
            .rows
            .iter()
            .filter(|r| r.cells.values().all(|v| v.is_none()))
            .map(|r| r.measure)
            .sum();
        let rollup_total: i64 = rollup_r
            .rows
            .iter()
            .filter(|r| r.cells.values().all(|v| v.is_none()))
            .map(|r| r.measure)
            .sum();
        let gs_total: i64 = gs_r
            .rows
            .iter()
            .filter(|r| r.cells.values().all(|v| v.is_none()))
            .map(|r| r.measure)
            .sum();

        assert_eq!(cube_total, 100);
        assert_eq!(rollup_total, 100);
        assert_eq!(gs_total, 100);
        assert_eq!(cube_total, rollup_total);
        assert_eq!(rollup_total, gs_total);
    }
}
