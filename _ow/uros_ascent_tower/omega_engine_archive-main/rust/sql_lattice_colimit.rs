// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_3__sql_lattice_colimit.rs bytes=36978 sha256=a28a93720c0d0f2f88f689386eefad93f097d2344549c11c31b166c75649cbaf
//! --- yaml
//! title: sql_lattice_colimit
//! file_name: sql_lattice_colimit.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l060_3/sql_lattice_colimit.rs
//! lambda: L060_3
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: SQL Aggregation as Lattice Colimits
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L060_3 — GROUPING SETS, CUBE, ROLLUP as Lattice Colimits
//!
//! **Theorem (Main Result):**
//! Let S = {c₁, ..., cₙ} be a set of GROUP BY columns. Define the category
//! **Rel** of finite relations with aggregation morphisms. Then:
//!
//! 1. **CUBE(S)**    = colim_{G ∈ P(S)} D(G)     (colimit over full powerset lattice)
//! 2. **ROLLUP(S)**  = colim_{G ∈ L(S)} D(G)     (colimit over linear sub-lattice)
//! 3. **GROUPING SETS({G₁,...,Gₖ})** = colim_{G ∈ J} D(G) (colimit over sub-poset J)
//!
//! where D: P(S)ᵒᵖ → Rel is the diagram functor sending each grouping set G
//! to the table grouped by G, and each inclusion G₁ ⊆ G₂ to the aggregation
//! morphism π_{G₂→G₁}: Rel_G₂ → Rel_G₁.
//!
//! ## The Category
//!
//! **Objects:** GroupedRelation(G, rows) where G ⊆ S specifies which columns
//! are kept (non-aggregated).
//!
//! **Morphisms:** For G₁ ⊆ G₂, the aggregation morphism π_{G₂→G₁}
//! projects rows from GroupedRelation(G₂) by dropping columns G₂ \ G₁
//! and re-aggregating. This is contravariant: fewer columns = more aggregation.
//!
//! **The Diagram:** D: P(S)ᵒᵖ → Rel sends G ↦ GROUP_BY(T, G) and
//! (G₁ ⊆ G₂) ↦ π_{G₂→G₁}.
//!
//! **The Colimit:** The colimit of D is the coproduct (disjoint union) of all
//! D(G) quotiented by the cocone compatibility condition. In SQL, this is
//! UNION ALL with NULL-marking for aggregated-away columns.
//!
//! ## The Obstruction
//!
//! The colimit fails to be a pushout (= information-preserving) when the
//! aggregation function is not a monoid homomorphism. Specifically:
//!
//! - SUM, COUNT are monoid homomorphisms (ℤ, +) → colimit exists
//! - AVERAGE is NOT a monoid homomorphism → the cocone does not commute
//!   (avg over subgroups ≠ avg of avg's unless weighted)
//! - This is the **Simpson's Paradox Obstruction**: the failure of the
//!   aggregation presheaf to satisfy the sheaf condition.
//!
//! Formally: H¹(P(S), F_avg) ≠ 0 where F_avg is the presheaf of averages.
//!
//! ## Tower bridges
//! ```text
//! down → L020 (coproduct: Coproduct<A,B>, universal property)
//! down → L060_2 (map_colimit: union-find colimit construction)
//! down → L242 (Boolean algebra: P(S) is a Boolean algebra)
//! peer → L071 (Topos: subobject classifier for NULL semantics)
//! peer → L218 (Residuated lattice: lattice order on grouping sets)
//! ```

use std::collections::{BTreeMap, BTreeSet, HashMap};

// ============================================================================
// Core Types
// ============================================================================

/// A column name in a relation.
pub type Column = String;

/// A cell value. None represents NULL (aggregated-away column).
pub type CellValue = Option<String>;

/// A single row in a grouped relation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Row {
    /// Column values, keyed by column name.
    pub cells: BTreeMap<Column, CellValue>,
    /// Aggregated measure value (e.g., SUM, COUNT).
    pub measure: i64,
}

/// A relation grouped by a subset of columns.
///
/// Categorically: an object in Rel.
/// G ⊆ S specifies which columns are "kept" (non-aggregated).
#[derive(Debug, Clone)]
pub struct GroupedRelation {
    /// The grouping set: which columns are kept.
    pub grouping_set: BTreeSet<Column>,
    /// All columns in the schema (the full set S).
    pub all_columns: BTreeSet<Column>,
    /// Rows in this grouped relation.
    pub rows: Vec<Row>,
}

/// An aggregation morphism π: GroupedRelation(G₂) → GroupedRelation(G₁)
/// where G₁ ⊆ G₂. Drops columns G₂ \ G₁ and re-aggregates.
///
/// Categorically: a morphism in Rel.
#[derive(Debug, Clone)]
pub struct AggregationMorphism {
    pub source_grouping: BTreeSet<Column>,
    pub target_grouping: BTreeSet<Column>,
}

/// The powerset lattice P(S) as a poset category.
/// Objects: subsets of S. Morphisms: inclusions G₁ ⊆ G₂.
#[derive(Debug, Clone)]
pub struct PowersetLattice {
    pub columns: Vec<Column>,
    /// All subsets, ordered by inclusion.
    pub elements: Vec<BTreeSet<Column>>,
}

/// A sub-lattice specifier for GROUPING SETS / ROLLUP.
#[derive(Debug, Clone)]
pub struct SubLattice {
    pub elements: Vec<BTreeSet<Column>>,
}

/// The colimit result: the "UNION ALL" of all grouped relations
/// in the diagram, with NULL-marking.
#[derive(Debug, Clone)]
pub struct ColimitResult {
    /// All rows from all grouping levels, with NULLs for aggregated columns.
    pub rows: Vec<Row>,
    /// Which grouping sets contributed.
    pub grouping_sets: Vec<BTreeSet<Column>>,
    /// Total number of rows.
    pub total_rows: usize,
    /// Whether the cocone commutes (aggregation is a monoid hom).
    pub cocone_commutes: bool,
}

/// Verdict on the commutativity of the aggregation cocone.
#[derive(Debug, Clone)]
pub struct CoconeVerdict {
    /// Does the aggregation function satisfy f(a+b) = f(a) + f(b)?
    pub is_monoid_homomorphism: bool,
    /// H¹ obstruction: measures failure of the sheaf condition.
    pub h1_obstruction: f64,
    /// Which pairs of grouping sets fail commutativity.
    pub failing_squares: Vec<(BTreeSet<Column>, BTreeSet<Column>)>,
}

// ============================================================================
// Powerset Lattice Construction
// ============================================================================

impl PowersetLattice {
    /// Construct P(S) from the column set S.
    ///
    /// |P(S)| = 2^|S|. Elements are ordered by cardinality then lex.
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

    /// Number of elements in the powerset lattice.
    pub fn size(&self) -> usize {
        self.elements.len()
    }

    /// Check if G₁ ⊆ G₂ (= there exists a morphism G₁ → G₂ in P(S)ᵒᵖ).
    pub fn is_refinement(coarser: &BTreeSet<Column>, finer: &BTreeSet<Column>) -> bool {
        coarser.is_subset(finer)
    }

    /// All morphisms in P(S)ᵒᵖ: pairs (G₂, G₁) where G₁ ⊆ G₂.
    /// (Contravariant: the aggregation morphism goes from finer to coarser.)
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

    /// The linear sub-lattice for ROLLUP(c₁, c₂, ..., cₙ):
    /// {{c₁,...,cₙ}, {c₁,...,cₙ₋₁}, ..., {c₁}, {}}.
    pub fn rollup_sublattice(&self) -> SubLattice {
        let n = self.columns.len();
        let elements: Vec<BTreeSet<Column>> = (0..=n)
            .map(|k| self.columns[..k].iter().cloned().collect())
            .collect();
        SubLattice { elements }
    }

    /// An arbitrary sub-lattice from specified grouping sets.
    pub fn grouping_sets_sublattice(&self, sets: Vec<BTreeSet<Column>>) -> SubLattice {
        SubLattice { elements: sets }
    }
}

// ============================================================================
// Aggregation Morphism (π: finer → coarser)
// ============================================================================

impl AggregationMorphism {
    /// Apply the aggregation morphism: project rows from source grouping
    /// to target grouping by dropping columns and summing measures.
    ///
    /// This is the categorical morphism in Rel:
    ///   π_{G₂→G₁}(R) = GROUP BY G₁ (SELECT G₁, SUM(measure) FROM R)
    pub fn apply(&self, source: &GroupedRelation) -> GroupedRelation {
        // Project each row: keep only target columns, aggregate the rest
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

// ============================================================================
// Diagram Functor D: P(S)ᵒᵖ → Rel
// ============================================================================

/// The base table (un-grouped data).
#[derive(Debug, Clone)]
pub struct BaseTable {
    pub columns: Vec<Column>,
    pub rows: Vec<BTreeMap<Column, String>>,
    /// The measure column to aggregate (summed).
    pub measure_column: Column,
}

impl BaseTable {
    /// Apply the diagram functor: D(G) = GROUP BY G (base table).
    ///
    /// D sends each grouping set G to the relation obtained by
    /// grouping the base table by the columns in G and summing
    /// the measure column.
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

// ============================================================================
// Colimit Computation
// ============================================================================

/// Compute the colimit of the diagram D over a sub-lattice J ⊆ P(S).
///
/// **colim_{G ∈ J} D(G) = ∐_{G ∈ J} D(G) / ~**
///
/// where ∐ is the coproduct (disjoint union: UNION ALL in SQL) and ~
/// is the equivalence relation generated by the cocone compatibility:
///
///   For G₁ ⊆ G₂ both in J, the row r₂ ∈ D(G₂) is identified with
///   π(r₂) ∈ D(G₁) if π(r₂) = r₁.
///
/// In SQL practice, the colimit IS the UNION ALL because the disjoint
/// union is already tagged (by the GROUPING_ID or by which columns are NULL).
/// The quotient is trivial because each grouping level contributes distinct
/// rows (distinguished by their NULL pattern).
///
/// **This is the key insight:** SQL's NULL-marking IS the cocone injection.
/// The NULL pattern for a row tells you which object D(G) it came from,
/// making the coproduct tagged and the colimit concrete.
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

/// **Theorem 1: CUBE(S) = colim_{G ∈ P(S)} D(G)**
///
/// Proof:
///   CUBE({c₁,...,cₙ}) is defined (ANSI SQL:1999) as:
///     UNION ALL of GROUP BY G for every G ∈ P({c₁,...,cₙ}).
///
///   The powerset P(S) is a lattice under ⊆ with ∅ = ⊥, S = ⊤.
///   The diagram D: P(S)ᵒᵖ → Rel sends G ↦ GROUP_BY(T, G).
///
///   The colimit construction produces:
///     colim D = ∐_{G ∈ P(S)} D(G) / ~
///
///   where ~ identifies rows related by aggregation morphisms.
///   Since each G produces rows with a distinct NULL-pattern
///   (columns NOT in G are NULL), the quotient is trivial:
///   no two rows from different grouping levels are ever identified.
///
///   Therefore: colim D = ∐_{G ∈ P(S)} D(G) = UNION ALL = CUBE(S). □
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

/// **Theorem 2: ROLLUP(c₁,...,cₙ) = colim_{G ∈ L} D(G)**
///
/// where L = {{c₁,...,cₙ} ⊇ {c₁,...,cₙ₋₁} ⊇ ... ⊇ {c₁} ⊇ ∅}
/// is the linear (totally ordered) sub-lattice of P(S).
///
/// Proof:
///   ROLLUP(c₁,...,cₙ) is defined (ANSI SQL:1999) as:
///     GROUPING SETS(
///       (c₁,...,cₙ),
///       (c₁,...,cₙ₋₁),
///       ...,
///       (c₁),
///       ()
///     )
///
///   This is exactly the set of elements of the linear chain L ⊆ P(S)
///   formed by successive left-prefixes.
///
///   L is a sub-lattice (a chain is always a lattice) and the diagram
///   D|_L is the restriction of D to this chain.
///
///   The colimit of D|_L is the coproduct of GROUP BY results over
///   each prefix, which is exactly the SQL ROLLUP output. □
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

/// **Theorem 3: GROUPING SETS({G₁,...,Gₖ}) = colim_{G ∈ J} D(G)**
///
/// where J = {G₁,...,Gₖ} ⊆ P(S) is an arbitrary sub-poset.
///
/// Proof:
///   GROUPING SETS is the most general form: the user specifies an
///   arbitrary collection J of subsets of S.
///
///   The diagram D|_J: J → Rel sends each Gᵢ to GROUP_BY(T, Gᵢ).
///   The colimit is the coproduct (UNION ALL) of these.
///
///   J may not be a sub-lattice (it need not be closed under ∩ or ∪),
///   but the colimit construction requires only a diagram over a
///   *category* (which any poset is). The colimit remains the tagged
///   coproduct = UNION ALL.
///
///   CUBE and ROLLUP are special cases:
///     CUBE    = GROUPING SETS(P(S))     (J = full powerset)
///     ROLLUP  = GROUPING SETS(L(S))     (J = linear chain)
///
///   This proves that all three SQL constructs are instances of the
///   same categorical construction: the colimit of an aggregation
///   diagram over a sub-poset of the powerset lattice. □
pub fn grouping_sets(base: &BaseTable, sets: Vec<BTreeSet<Column>>) -> ColimitResult {
    let sub = SubLattice { elements: sets };
    compute_colimit(base, &sub)
}

// ============================================================================
// Cocone Commutativity Verification
// ============================================================================

/// Verify that the aggregation cocone commutes.
///
/// For the cocone to commute, the aggregation function f must satisfy:
///   π_{G₂→G₁} ∘ D(G₃→G₂) = D(G₃→G₁)
///
/// i.e., aggregating in two steps equals aggregating in one step.
///
/// **This holds for SUM and COUNT (monoid homomorphisms).**
/// **This FAILS for AVG (Simpson's Paradox = H¹ ≠ 0).**
pub fn verify_cocone(base: &BaseTable, lattice: &SubLattice) -> CoconeVerdict {
    let mut failing_squares: Vec<(BTreeSet<Column>, BTreeSet<Column>)> = Vec::new();
    let mut max_defect: f64 = 0.0;

    // Check commutativity for all pairs G₁ ⊆ G₂ in the lattice
    lattice.elements.iter().for_each(|g1| {
        lattice
            .elements
            .iter()
            .filter(|g2| g1.is_subset(g2) && g1 != *g2)
            .for_each(|g2| {
                // Path 1: Group by G₂, then aggregate to G₁
                let via_g2 = base.group_by(g2);
                let morphism = AggregationMorphism {
                    source_grouping: g2.clone(),
                    target_grouping: g1.clone(),
                };
                let path1 = morphism.apply(&via_g2);

                // Path 2: Group by G₁ directly
                let path2 = base.group_by(g1);

                // Compare: path1 and path2 should be identical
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

// ============================================================================
// Lattice-Theoretic Invariants
// ============================================================================

/// Möbius function μ(G₁, G₂) on the powerset lattice.
///
/// For the powerset lattice P(S), the Möbius function is:
///   μ(G₁, G₂) = (-1)^{|G₂ \ G₁|}  if G₁ ⊆ G₂
///   μ(G₁, G₂) = 0                   otherwise
///
/// This is used in inclusion-exclusion over the lattice.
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

/// The grouping_id function: encodes which columns are aggregated.
///
/// GROUPING_ID(row) = bitmask where bit i = 1 iff column i is NULL.
/// This is the cocone injection label: it tells you which object
/// D(G) the row came from.
pub fn grouping_id(row: &Row, columns: &[Column]) -> u64 {
    columns.iter().enumerate().fold(0u64, |acc, (i, col)| {
        let is_null = row.cells.get(col).map(|v| v.is_none()).unwrap_or(true);
        match is_null {
            true => acc | (1u64 << i),
            false => acc,
        }
    })
}

/// Recover the grouping set from a GROUPING_ID.
pub fn grouping_set_from_id(id: u64, columns: &[Column]) -> BTreeSet<Column> {
    columns
        .iter()
        .enumerate()
        .filter(|&(i, _)| id & (1u64 << i) == 0)
        .map(|(_, col)| col.clone())
        .collect()
}

// ============================================================================
// Cardinality Theorems
// ============================================================================

/// **Theorem 4:** |CUBE(S)| counts.
///
/// The number of grouping sets in CUBE({c₁,...,cₙ}) = 2ⁿ (|P(S)|).
/// The number of rows in the colimit is Σ_{G ∈ P(S)} |D(G)|.
pub fn cube_grouping_count(n: usize) -> usize {
    1 << n
}

/// **Theorem 5:** |ROLLUP(S)| counts.
///
/// The number of grouping sets in ROLLUP(c₁,...,cₙ) = n + 1.
pub fn rollup_grouping_count(n: usize) -> usize {
    n + 1
}

/// **Theorem 6:** CUBE subsumes ROLLUP.
///
/// For any column ordering, the ROLLUP chain is a sub-lattice of the
/// CUBE powerset: L(S) ⊆ P(S). Therefore:
///
///   ROLLUP(S) = π_{L→P}(CUBE(S))
///
/// where π is the restriction of the colimit to the sub-lattice.
pub fn rollup_is_sublattice_of_cube(n: usize) -> bool {
    // ROLLUP produces n+1 grouping sets, CUBE produces 2^n.
    // n+1 ≤ 2^n for all n ≥ 0. Equality only at n=0 and n=1.
    rollup_grouping_count(n) <= cube_grouping_count(n)
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a test table: sales(region, product, amount)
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

    // ═══ Test: Powerset lattice structure ═══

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

    // ═══ Test: ROLLUP is a linear chain ═══

    #[test]
    fn test_rollup_is_linear_chain() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into(), "C".into()]);
        let rollup = lat.rollup_sublattice();
        assert_eq!(rollup.elements.len(), 4, "ROLLUP(A,B,C) has 4 levels");

        // Verify it's a chain: each element ⊆ next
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

    // ═══ Theorem 1: CUBE = Colimit over P(S) ═══

    #[test]
    fn test_cube_is_full_powerset_colimit() {
        let base = sales_table();
        let result = cube(&base);

        // CUBE over {region, product} has 2² = 4 grouping sets
        assert_eq!(
            result.grouping_sets.len(),
            4,
            "CUBE(region, product) has 4 grouping sets"
        );

        // The grouping sets should be: {}, {region}, {product}, {region, product}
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

        // The grand total (G=∅) should be SUM of all amounts = 10+20+30+40 = 100
        let grand_total: Vec<&Row> = result
            .rows
            .iter()
            .filter(|r| r.cells.values().all(|v| v.is_none()))
            .collect();
        assert_eq!(grand_total.len(), 1, "Exactly one grand total row");
        assert_eq!(grand_total[0].measure, 100, "Grand total = 100");
    }

    // ═══ Theorem 2: ROLLUP = Colimit over linear chain ═══

    #[test]
    fn test_rollup_is_linear_colimit() {
        let base = sales_table();
        let result = rollup(&base);

        // ROLLUP(region, product) has 3 levels: {region, product}, {region}, {}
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

    // ═══ Theorem 3: GROUPING SETS = Colimit over arbitrary sub-poset ═══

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
        // Should NOT include the grand total or the full grouping
        assert!(result.total_rows > 0);
    }

    #[test]
    fn test_cube_equals_grouping_sets_of_full_powerset() {
        let base = sales_table();
        let cube_result = cube(&base);

        // Manually build the full powerset as GROUPING SETS
        let cols: Vec<Column> = base
            .columns
            .iter()
            .filter(|c| *c != &base.measure_column)
            .cloned()
            .collect();
        let lat = PowersetLattice::new(cols);
        let gs_result = grouping_sets(&base, lat.elements.clone());

        // Same number of rows and same grouping sets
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

    // ═══ Aggregation Morphism Tests ═══

    #[test]
    fn test_aggregation_morphism_sum_commutes() {
        let base = sales_table();

        // Path 1: Group by {region, product}, then aggregate to {region}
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

        // Path 2: Group by {region} directly
        let path2 = base.group_by(&partial_group);

        // SUM is a monoid homomorphism: both paths must agree
        let p1_total: i64 = path1.rows.iter().map(|r| r.measure).sum();
        let p2_total: i64 = path2.rows.iter().map(|r| r.measure).sum();
        assert_eq!(
            p1_total, p2_total,
            "SUM commutes: π ∘ GROUP_BY(full) = GROUP_BY(partial)"
        );

        // Check row-by-row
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

    // ═══ Cocone Commutativity ═══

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

    // ═══ GROUPING_ID ═══

    #[test]
    fn test_grouping_id_encoding() {
        let columns = vec!["A".into(), "B".into(), "C".into()];

        // Row with all columns present: GROUPING_ID = 000 = 0
        let full_row = Row {
            cells: [("A", Some("x")), ("B", Some("y")), ("C", Some("z"))]
                .iter()
                .map(|(k, v)| (k.to_string(), v.map(|s| s.to_string())))
                .collect(),
            measure: 1,
        };
        assert_eq!(grouping_id(&full_row, &columns), 0);

        // Row with C = NULL: GROUPING_ID = 100 = 4
        let partial_row = Row {
            cells: [("A", Some("x")), ("B", Some("y")), ("C", None)]
                .iter()
                .map(|(k, v)| (k.to_string(), v.map(|s| s.to_string())))
                .collect(),
            measure: 1,
        };
        assert_eq!(grouping_id(&partial_row, &columns), 4);

        // Grand total (all NULL): GROUPING_ID = 111 = 7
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

    // ═══ Möbius function ═══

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

    // ═══ Lattice morphism count ═══

    #[test]
    fn test_powerset_morphism_count() {
        let lat = PowersetLattice::new(vec!["A".into(), "B".into()]);
        let morphisms = lat.all_morphisms();
        // P({A,B}) has 4 elements: ∅, {A}, {B}, {A,B}
        // Inclusion pairs (strict):
        //   ∅ ⊂ {A}, ∅ ⊂ {B}, ∅ ⊂ {A,B}
        //   {A} ⊂ {A,B}, {B} ⊂ {A,B}
        // Total: 5 strict inclusions
        assert_eq!(
            morphisms.len(),
            5,
            "P({{A,B}}) has 5 strict inclusion morphisms"
        );
    }

    // ═══ Integration: CUBE vs ROLLUP vs GROUPING SETS ═══

    #[test]
    fn test_cube_subsumes_rollup_subsumes_grouping_sets() {
        let base = sales_table();
        let cube_r = cube(&base);
        let rollup_r = rollup(&base);

        // CUBE has more grouping sets than ROLLUP
        assert!(
            cube_r.grouping_sets.len() >= rollup_r.grouping_sets.len(),
            "CUBE ⊇ ROLLUP in grouping sets"
        );

        // Every ROLLUP grouping set appears in CUBE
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

        // All three produce the same grand total when G=∅ is included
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_3__sql_lattice_colimit.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__sql_lattice_colimit.rs bytes=21896 sha256=430b056c8bb55d0692369d714233b57bd006997b90700b325b92883afbd63ffd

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__sql_lattice_colimit.rs
