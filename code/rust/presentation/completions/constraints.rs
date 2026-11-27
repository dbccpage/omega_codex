//! Finite constraint networks: restriction, gluing, augmentation and exact
//! enumeration (DER-66, TFQ-0656).
//!
//! DER-66 / TFQ-0656  WitnessedDifference.FiniteConstraintRepresentation
//! Lean: `Network`, `Family`, `restrict`, `Global`, `Local`, `Compatible`, `Cover`,
//!       `glue`, `restrict_compatible`, `restrict_local`, `glue_restrict`,
//!       `restrict_glue`, `glue_global`, `unique_gluing`,
//!       `concrete_solution_iff_certificate`, `indicator`,
//!       `indicator_difference_zero_iff`, `ZeroDefect`, `zero_defect_iff_compatible`,
//!       `augment`, `augmented_cover`, `augmentation_preserves_original_goal`,
//!       `arbitrary_network_faithful`, `cartesian`, `cartesian_exact`,
//!       `cartesian_empty_domain`, `constructed_exhaustion`, `rename_predicate_iff`,
//!       `Joined`, `join_exact`, `Projected`, `projection_join_contains_original`,
//!       `lossless_split_iff_no_spurious`, `Auxiliary`, `auxiliary_forward`,
//!       `auxiliary_backward`, `auxiliary_roundtrip`, `empty_domain_refutes`,
//!       `empty_relation_refutes`.
//! Provenance: new (written from the Lean module; the legacy Python
//! parser/storage implementation the Lean header mentions is not ported).
//! Not carried: the `History`/`System` transport statements
//! (`concrete_history_sound`, `concrete_history_solution_iff`), which belong to
//! `FaithfulRepresentation`.
//!
//! Variables are `0..n_vars`, values are `u32`. A scope is a list of distinct
//! variables; a row over a scope lists one value per scope position; a relation
//! is the explicit list of admitted rows (actual membership, not solution bits).

pub type Value = u32;
/// One row per constraint, aligned with that constraint's scope.
pub type Family = Vec<Vec<Value>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Network {
    domain: Vec<Vec<Value>>,
    scopes: Vec<Vec<usize>>,
    relations: Vec<Vec<Vec<Value>>>,
}

impl Network {
    pub fn new(
        domain: Vec<Vec<Value>>,
        scopes: Vec<Vec<usize>>,
        relations: Vec<Vec<Vec<Value>>>,
    ) -> Result<Self, &'static str> {
        if scopes.len() != relations.len() {
            return Err("one relation per scope required");
        }
        for (scope, rows) in scopes.iter().zip(&relations) {
            for (pos, &v) in scope.iter().enumerate() {
                if v >= domain.len() {
                    return Err("scope names an undeclared variable");
                }
                if scope[..pos].contains(&v) {
                    return Err("scope repeats a variable");
                }
            }
            if rows.iter().any(|row| row.len() != scope.len()) {
                return Err("relation row does not match its scope");
            }
        }
        Ok(Self { domain, scopes, relations })
    }

    pub fn n_vars(&self) -> usize {
        self.domain.len()
    }

    pub fn n_constraints(&self) -> usize {
        self.scopes.len()
    }

    pub fn domain(&self) -> &[Vec<Value>] {
        &self.domain
    }

    pub fn relations(&self) -> &[Vec<Vec<Value>>] {
        &self.relations
    }

    fn check_assignment(&self, x: &[Value]) -> Result<(), &'static str> {
        if x.len() == self.n_vars() {
            Ok(())
        } else {
            Err("assignment length differs from the variable count")
        }
    }

    fn check_family(&self, f: &Family) -> Result<(), &'static str> {
        if f.len() != self.n_constraints() {
            return Err("family does not have one row per constraint");
        }
        if f.iter().zip(&self.scopes).any(|(row, scope)| row.len() != scope.len()) {
            return Err("family row does not match its scope");
        }
        Ok(())
    }

    /// `restrict`: the family of restrictions of a total assignment.
    pub fn restrict(&self, x: &[Value]) -> Result<Family, &'static str> {
        self.check_assignment(x)?;
        Ok(self.scopes.iter().map(|scope| scope.iter().map(|&v| x[v]).collect()).collect())
    }

    /// `Global`: every value lies in its domain and every restricted row is admitted.
    pub fn global(&self, x: &[Value]) -> Result<bool, &'static str> {
        let f = self.restrict(x)?;
        Ok(x.iter().zip(&self.domain).all(|(a, dom)| dom.contains(a))
            && f.iter().zip(&self.relations).all(|(row, rows)| rows.contains(row)))
    }

    /// `Local`: every row is admitted by its relation and takes values in the domains.
    pub fn local(&self, f: &Family) -> Result<bool, &'static str> {
        self.check_family(f)?;
        for i in 0..f.len() {
            if !self.relations[i].contains(&f[i]) {
                return Ok(false);
            }
            if self.scopes[i].iter().zip(&f[i]).any(|(&v, a)| !self.domain[v].contains(a)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Compatible`: rows agree on every shared variable.
    pub fn compatible(&self, f: &Family) -> Result<bool, &'static str> {
        self.check_family(f)?;
        for i in 0..f.len() {
            for j in 0..f.len() {
                for (pi, &v) in self.scopes[i].iter().enumerate() {
                    if let Some(pj) = self.scopes[j].iter().position(|&w| w == v) {
                        if f[i][pi] != f[j][pj] {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    /// A `Cover`: for every variable the first constraint whose scope contains
    /// it. Refused when a variable occurs in no scope (use `augment` first).
    pub fn first_cover(&self) -> Result<Vec<usize>, &'static str> {
        (0..self.n_vars())
            .map(|v| {
                self.scopes
                    .iter()
                    .position(|scope| scope.contains(&v))
                    .ok_or("variable occurs in no scope: no cover")
            })
            .collect()
    }

    fn check_cover(&self, cover: &[usize]) -> Result<(), &'static str> {
        if cover.len() != self.n_vars() {
            return Err("cover is not defined on every variable");
        }
        for (v, &i) in cover.iter().enumerate() {
            if i >= self.n_constraints() || !self.scopes[i].contains(&v) {
                return Err("cover names a scope that does not contain the variable");
            }
        }
        Ok(())
    }

    /// `glue`: read every variable from the row its cover names.
    pub fn glue(&self, cover: &[usize], f: &Family) -> Result<Vec<Value>, &'static str> {
        self.check_cover(cover)?;
        self.check_family(f)?;
        Ok(cover
            .iter()
            .enumerate()
            .map(|(v, &i)| {
                let pos = self.scopes[i].iter().position(|&w| w == v).unwrap_or(0);
                f[i][pos]
            })
            .collect())
    }

    /// `ZeroDefect`: `indicator (f i v) a - indicator (glue cover f v) a = 0` for
    /// every constraint, scope variable and test value. Test values range over the
    /// declared domains together with the two values being compared, which is
    /// enough to decide the statement for all values.
    pub fn zero_defect(&self, cover: &[usize], f: &Family) -> Result<bool, &'static str> {
        let glued = self.glue(cover, f)?;
        for i in 0..f.len() {
            for (pos, &v) in self.scopes[i].iter().enumerate() {
                let mut tests: Vec<Value> = self.domain[v].clone();
                tests.push(f[i][pos]);
                tests.push(glued[v]);
                if tests.iter().any(|&a| indicator(f[i][pos], a) - indicator(glued[v], a) != 0) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `augment`: add one unary domain row per variable. The constraint index of
    /// the row for variable `v` is `n_constraints() + v` (Lean `Sum.inr v`).
    pub fn augment(&self) -> Network {
        let mut scopes = self.scopes.clone();
        let mut relations = self.relations.clone();
        for (v, dom) in self.domain.iter().enumerate() {
            scopes.push(vec![v]);
            relations.push(dom.iter().map(|&a| vec![a]).collect());
        }
        Network { domain: self.domain.clone(), scopes, relations }
    }

    /// `augmented_cover` for the network returned by `augment` on `self`.
    pub fn augmented_cover(&self) -> Vec<usize> {
        (0..self.n_vars()).map(|v| self.n_constraints() + v).collect()
    }

    /// Exhaustive search for a `Global` assignment over the constructed product
    /// of the domains (`constructed_exhaustion`). `Ok(None)` means the whole
    /// product was scanned and nothing was accepted.
    pub fn find_global(&self, limit: usize) -> Result<Option<Vec<Value>>, &'static str> {
        for x in cartesian(&self.domain, limit)? {
            if self.global(&x)? {
                return Ok(Some(x));
            }
        }
        Ok(None)
    }

    /// Exhaustive search for a certificate (`Local` and `Compatible` family) over
    /// the product of the relations.
    pub fn find_certificate(&self, limit: usize) -> Result<Option<Family>, &'static str> {
        for f in cartesian(&self.relations, limit)? {
            if self.local(&f)? && self.compatible(&f)? {
                return Ok(Some(f));
            }
        }
        Ok(None)
    }
}

/// `indicator value test`.
pub fn indicator(value: Value, test: Value) -> i128 {
    if value == test {
        1
    } else {
        0
    }
}

/// `cartesian`: the list of all choice lists, one entry from each row in order.
/// Refused when the product has more than `limit` elements.
pub fn cartesian<T: Clone>(rows: &[Vec<T>], limit: usize) -> Result<Vec<Vec<T>>, &'static str> {
    let mut size: usize = 1;
    for row in rows {
        size = size.checked_mul(row.len()).ok_or("product size overflow refused")?;
    }
    if size > limit {
        return Err("product exceeds the caller's enumeration limit");
    }
    let mut out: Vec<Vec<T>> = vec![Vec::new()];
    for row in rows {
        let mut next = Vec::with_capacity(out.len() * row.len());
        for prefix in &out {
            for a in row {
                let mut xs = prefix.clone();
                xs.push(a.clone());
                next.push(xs);
            }
        }
        out = next;
    }
    Ok(out)
}

/// `Choices rows xs`: `xs` picks one entry from each row, in order.
pub fn choices<T: PartialEq>(rows: &[Vec<T>], xs: &[T]) -> bool {
    rows.len() == xs.len() && rows.iter().zip(xs).all(|(row, a)| row.contains(a))
}

/// `Projected relation p`: the image of a finite relation under the projection to
/// the listed columns (duplicates removed).
pub fn projected(relation: &[Vec<Value>], cols: &[usize]) -> Result<Vec<Vec<Value>>, &'static str> {
    let mut out: Vec<Vec<Value>> = Vec::new();
    for row in relation {
        let image = project_row(row, cols)?;
        if !out.contains(&image) {
            out.push(image);
        }
    }
    Ok(out)
}

fn project_row(row: &[Value], cols: &[usize]) -> Result<Vec<Value>, &'static str> {
    cols.iter()
        .map(|&c| row.get(c).copied().ok_or("projection column outside the row"))
        .collect()
}

/// `Joined (Projected relation pl) (Projected relation pr) pl pr x`.
pub fn joined_projections(
    relation: &[Vec<Value>],
    left_cols: &[usize],
    right_cols: &[usize],
    x: &[Value],
) -> Result<bool, &'static str> {
    Ok(projected(relation, left_cols)?.contains(&project_row(x, left_cols)?)
        && projected(relation, right_cols)?.contains(&project_row(x, right_cols)?))
}

/// The rows of `universe` that the join of the two projections admits but the
/// relation does not. `lossless_split_iff_no_spurious`: the split is lossless
/// on `universe` exactly when this list is empty.
pub fn spurious_rows(
    relation: &[Vec<Value>],
    left_cols: &[usize],
    right_cols: &[usize],
    universe: &[Vec<Value>],
) -> Result<Vec<Vec<Value>>, &'static str> {
    let mut out = Vec::new();
    for x in universe {
        if joined_projections(relation, left_cols, right_cols, x)? && !relation.contains(x) {
            out.push(x.clone());
        }
    }
    Ok(out)
}

/// `Auxiliary good f pair`: `good pair.1` and `pair.2 = f pair.1`.
pub fn auxiliary<X, Y: PartialEq>(good: impl Fn(&X) -> bool, f: impl Fn(&X) -> Y, pair: &(X, Y)) -> bool {
    good(&pair.0) && pair.1 == f(&pair.0)
}

/// `rename_predicate_iff` on listed points: refused unless `back (forth x) = x`
/// on every listed point; then reports whether `good (back (forth x))` and
/// `good x` agree everywhere (they must).
pub fn rename_preserves<X: PartialEq, Y>(
    good: impl Fn(&X) -> bool,
    forth: impl Fn(&X) -> Y,
    back: impl Fn(&Y) -> X,
    xs: &[X],
) -> Result<bool, &'static str> {
    for x in xs {
        if back(&forth(x)) != *x {
            return Err("recoding is not inverted by the declared inverse");
        }
    }
    Ok(xs.iter().all(|x| good(&back(&forth(x))) == good(x)))
}
