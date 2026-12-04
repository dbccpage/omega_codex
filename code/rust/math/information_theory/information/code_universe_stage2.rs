//! DER-14200, DER-14201, and DER-14202. Stage 2 finite checks for the reflected
//! code universe `U` (`OWE-201`), well-founded `W`-tree succession naturals and
//! functional step-recursion (`OWE-250`, `OWE-251`), and rung R3 commuting
//! translation non-uniqueness (`OWE-34`) together with the pair-record to
//! aggregate-totals homomorphism (`OWE-35`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.CodeUniverse`
//!   (`fm/lean/Math/WitnessedDifference/CodeUniverse.lean`)
//! - `WitnessedDifference.WCodeSuccession`
//!   (`fm/lean/Math/WitnessedDifference/WCodeSuccession.lean`)
//! - `WitnessedDifference.SuccessionTranslationTotals`
//!   (`fm/lean/WitnessedDifference/SuccessionTranslationTotals.lean`)
//!
//! Legacy source: none. Integers only where finite counts or state indices are
//! checked, zero floats, 100% checked arithmetic and `try_from` conversions
//! returning [`Refused`]. Note that [`WTree`], [`zero_w`], [`succ_w`],
//! [`step_rec`], and [`add_w`] use zero integer types or arithmetic inside their
//! construction and recursion.

/// Typed refusal returned whenever an integer operation overflows, a conversion
/// leaves its target width, a bounded census parameter exceeds its declared cap,
/// or a finite model input violates structural invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DomainBound { param: &'static str, given: usize, max: usize },
    InvalidModel { reason: &'static str },
}

/// Checked `usize` addition with explicit refusal tag.
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` exponentiation with explicit refusal tag.
pub fn ck_pow(base: usize, exp: u32, op: &'static str) -> Result<usize, Refused> {
    base.checked_pow(exp).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32 -> usize` conversion with explicit refusal tag.
pub fn ck_usize_from_u32(val: u32, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32` left shift with explicit refusal tag (rejecting both shift-width
/// overflow and nonzero high-bit truncation).
pub fn ck_shl_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    if shift >= u32::BITS || (val != 0 && shift > val.leading_zeros()) {
        return Err(Refused::Overflow { op });
    }
    val.checked_shl(shift).ok_or(Refused::Overflow { op })
}

/// Checked `u32` right shift with explicit refusal tag.
pub fn ck_shr_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

/// Checked factorial `n!` on bounded finite carrier sizes.
pub fn ck_factorial(n: usize) -> Result<usize, Refused> {
    let mut acc: usize = 1;
    let mut k: usize = 1;
    while k <= n {
        acc = ck_mul(acc, k, "ck_factorial mul")?;
        k = ck_add(k, 1, "ck_factorial step")?;
    }
    Ok(acc)
}

fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

fn slice_mut<'a, T>(
    xs: &'a mut [T],
    idx: usize,
    reason: &'static str,
) -> Result<&'a mut T, Refused> {
    xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })
}

fn matrix_bool(table: &[Vec<bool>], r: usize, c: usize) -> Result<bool, Refused> {
    let row = slice_ref(table, r, "matrix_bool row out of bounds")?;
    let cell = slice_ref(row, c, "matrix_bool col out of bounds")?;
    Ok(*cell)
}

// ============================================================================
// 1. Code Universe Evaluator & Witness-Table Interpreter (`DER-14200`)
// ============================================================================

/// Finite reflected syntax of universe codes `U` covering `Empty`, `Unit`,
/// `Floor(k)`, `Sigma`, `Pi`, `Subtype`, `Quot`, and bounded-depth `W`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UCode {
    Empty,
    Unit,
    /// Supplied floor carrier of finite cardinality `k` (`0..=4` in witness mode).
    Floor(usize),
    /// Dependent sum `Sigma(base, b)` with one fibre code per element of `El(base)`.
    Sigma {
        base: Box<UCode>,
        fibres: Vec<UCode>,
    },
    /// Dependent product `Pi(domain, b)` with one fibre code per element of `El(domain)`.
    Pi {
        domain: Box<UCode>,
        fibres: Vec<UCode>,
    },
    /// Subtype `{ x : El(base) // predicate[x] }`.
    Subtype {
        base: Box<UCode>,
        predicate: Vec<bool>,
    },
    /// Quotient `Quot(El(base), equiv_table)` by an explicit equivalence table.
    Quot {
        base: Box<UCode>,
        equiv_table: Vec<Vec<bool>>,
    },
    /// Bounded-depth well-founded tree code `W_{<= depth_bound}(El(shape), arities)`.
    W {
        shape: Box<UCode>,
        arities: Vec<UCode>,
        depth_bound: usize,
    },
}

/// Decoded witness element of `El(c)` produced by the witness-table interpreter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ElWitness {
    UnitVal,
    FloorVal(usize),
    SigmaPair(Box<ElWitness>, Box<ElWitness>),
    PiTable(Vec<ElWitness>),
    SubtypeVal(Box<ElWitness>),
    QuotClass(usize),
    WNode {
        shape_idx: usize,
        children: Vec<ElWitness>,
    },
}

/// Host carrier element mirroring the top-level former of a `UCode` node for
/// explicit `El(c) <-> HostCarrier` bijection checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostElement {
    HostUnit,
    HostFloor(usize),
    HostSigma { fst_idx: usize, snd: ElWitness },
    HostPi { values: Vec<ElWitness> },
    HostSubtype { base_idx: usize, witness: ElWitness },
    HostQuot { class_rep: usize },
    HostW { tag_idx: usize, subtrees: Vec<ElWitness> },
}

/// Explicit two-sided bijection table between `{0..m-1}` (`El(c)` witness indices)
/// and `{0..n-1}` (`HostCarrier` indices).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeBijection {
    pub forward: Vec<usize>,
    pub backward: Vec<usize>,
}

/// Summary of the bounded `DER-14200` code-universe census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeUniverseCensusSummary {
    pub total_codes_evaluated: usize,
    pub strict_no_floor_codes: usize,
    pub closure_no_floor_codes: usize,
    pub no_floor_exceeding_one: usize,
    pub floor_le_one_codes: usize,
    pub floor_le_one_exceeding_one: usize,
    pub floor_two_reaching_two_or_more: usize,
    pub witness_card_mismatches: usize,
    pub host_bijection_failures: usize,
}

/// Strict syntactic check: `true` iff zero `Floor(_)` leaves appear anywhere in `c`.
pub fn no_floor_strict(c: &UCode) -> bool {
    match c {
        UCode::Empty | UCode::Unit => true,
        UCode::Floor(_) => false,
        UCode::Sigma { base, fibres } => {
            no_floor_strict(base) && fibres.iter().all(no_floor_strict)
        }
        UCode::Pi { domain, fibres } => {
            no_floor_strict(domain) && fibres.iter().all(no_floor_strict)
        }
        UCode::Subtype { base, .. } => no_floor_strict(base),
        UCode::Quot { base, .. } => no_floor_strict(base),
        UCode::W { shape, arities, .. } => {
            no_floor_strict(shape) && arities.iter().all(no_floor_strict)
        }
    }
}

/// Enlarged `NoFloor` closure matching `DER-14200`: `Pi` allows an arbitrary domain
/// provided every codomain fibre satisfies `no_floor`, and `W` allows arbitrary
/// arities provided `shape` satisfies `no_floor`.
pub fn no_floor(c: &UCode) -> bool {
    match c {
        UCode::Empty | UCode::Unit => true,
        UCode::Floor(_) => false,
        UCode::Sigma { base, fibres } => no_floor(base) && fibres.iter().all(no_floor),
        UCode::Pi { fibres, .. } => fibres.iter().all(no_floor),
        UCode::Subtype { base, .. } => no_floor(base),
        UCode::Quot { base, .. } => no_floor(base),
        UCode::W { shape, .. } => no_floor(shape),
    }
}

/// Maximum floor parameter `k` appearing in any `Floor(k)` leaf of `c` (`0` if none).
pub fn max_floor_arity(c: &UCode) -> usize {
    match c {
        UCode::Empty | UCode::Unit => 0,
        UCode::Floor(k) => *k,
        UCode::Sigma { base, fibres } => {
            let mut m = max_floor_arity(base);
            for f in fibres {
                let fm = max_floor_arity(f);
                if fm > m {
                    m = fm;
                }
            }
            m
        }
        UCode::Pi { domain, fibres } => {
            let mut m = max_floor_arity(domain);
            for f in fibres {
                let fm = max_floor_arity(f);
                if fm > m {
                    m = fm;
                }
            }
            m
        }
        UCode::Subtype { base, .. } => max_floor_arity(base),
        UCode::Quot { base, .. } => max_floor_arity(base),
        UCode::W { shape, arities, .. } => {
            let mut m = max_floor_arity(shape);
            for a in arities {
                let am = max_floor_arity(a);
                if am > m {
                    m = am;
                }
            }
            m
        }
    }
}

/// Construct the discrete (`x == y`) equivalence table on `{0..n-1}`.
pub fn discrete_equiv_table(n: usize) -> Result<Vec<Vec<bool>>, Refused> {
    if n > 16 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 16 });
    }
    let mut table = vec![vec![false; n]; n];
    for i in 0..n {
        let row = slice_mut(&mut table, i, "discrete_equiv_table row")?;
        let cell = slice_mut(row, i, "discrete_equiv_table diag")?;
        *cell = true;
    }
    Ok(table)
}

/// Construct the coarse (`true` everywhere) equivalence table on `{0..n-1}`.
pub fn coarse_equiv_table(n: usize) -> Result<Vec<Vec<bool>>, Refused> {
    if n > 16 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 16 });
    }
    Ok(vec![vec![true; n]; n])
}

/// Check reflexivity, symmetry, and transitivity of an `n x n` boolean relation,
/// returning the list of canonical (least-index) equivalence-class representatives.
pub fn quotient_representatives(
    n: usize,
    equiv_table: &[Vec<bool>],
) -> Result<Vec<usize>, Refused> {
    if equiv_table.len() != n {
        return Err(Refused::InvalidModel {
            reason: "Quot equivalence table row count must match base cardinality",
        });
    }
    for r in 0..n {
        let row = slice_ref(equiv_table, r, "quotient_representatives row")?;
        if row.len() != n {
            return Err(Refused::InvalidModel {
                reason: "Quot equivalence table col count must match base cardinality",
            });
        }
    }
    for x in 0..n {
        if !matrix_bool(equiv_table, x, x)? {
            return Err(Refused::InvalidModel { reason: "Quot table is not reflexive" });
        }
        for y in 0..n {
            let xy = matrix_bool(equiv_table, x, y)?;
            let yx = matrix_bool(equiv_table, y, x)?;
            if xy != yx {
                return Err(Refused::InvalidModel { reason: "Quot table is not symmetric" });
            }
            if xy {
                for z in 0..n {
                    if matrix_bool(equiv_table, y, z)? && !matrix_bool(equiv_table, x, z)? {
                        return Err(Refused::InvalidModel {
                            reason: "Quot table is not transitive",
                        });
                    }
                }
            }
        }
    }
    let mut visited = vec![false; n];
    let mut reps = Vec::new();
    for x in 0..n {
        if *slice_ref(&visited, x, "quotient_representatives visited")? {
            continue;
        }
        reps.push(x);
        for y in 0..n {
            if matrix_bool(equiv_table, x, y)? {
                *slice_mut(&mut visited, y, "quotient_representatives mark")? = true;
            }
        }
    }
    Ok(reps)
}

/// Derived non-dependent product code `Prod(a, b) := Sigma(a, const b)`.
pub fn ucode_prod(a: UCode, b: UCode) -> Result<UCode, Refused> {
    let ca = eval_ucode_card(&a)?;
    if ca > 16 {
        return Err(Refused::DomainBound { param: "prod_base_card", given: ca, max: 16 });
    }
    Ok(UCode::Sigma { base: Box::new(a), fibres: vec![b; ca] })
}

/// Derived non-dependent function code `Arrow(a, b) := Pi(a, const b)`.
pub fn ucode_arrow(a: UCode, b: UCode) -> Result<UCode, Refused> {
    let ca = eval_ucode_card(&a)?;
    if ca > 16 {
        return Err(Refused::DomainBound { param: "arrow_domain_card", given: ca, max: 16 });
    }
    Ok(UCode::Pi { domain: Box::new(a), fibres: vec![b; ca] })
}

/// Exact cardinality evaluator `|El(c)|` using checked integer operations.
pub fn eval_ucode_card(c: &UCode) -> Result<usize, Refused> {
    match c {
        UCode::Empty => Ok(0),
        UCode::Unit => Ok(1),
        UCode::Floor(k) => {
            if *k > 64 {
                return Err(Refused::DomainBound { param: "floor_card", given: *k, max: 64 });
            }
            Ok(*k)
        }
        UCode::Sigma { base, fibres } => {
            let base_card = eval_ucode_card(base)?;
            if fibres.len() != base_card {
                return Err(Refused::InvalidModel {
                    reason: "Sigma fibres length must match El(base) cardinality",
                });
            }
            let mut sum: usize = 0;
            for f in fibres {
                let fc = eval_ucode_card(f)?;
                sum = ck_add(sum, fc, "eval_ucode_card Sigma")?;
            }
            Ok(sum)
        }
        UCode::Pi { domain, fibres } => {
            let dom_card = eval_ucode_card(domain)?;
            if fibres.len() != dom_card {
                return Err(Refused::InvalidModel {
                    reason: "Pi fibres length must match El(domain) cardinality",
                });
            }
            let mut prod: usize = 1;
            for f in fibres {
                let fc = eval_ucode_card(f)?;
                prod = ck_mul(prod, fc, "eval_ucode_card Pi")?;
            }
            Ok(prod)
        }
        UCode::Subtype { base, predicate } => {
            let base_card = eval_ucode_card(base)?;
            if predicate.len() != base_card {
                return Err(Refused::InvalidModel {
                    reason: "Subtype predicate length must match El(base) cardinality",
                });
            }
            let mut kept: usize = 0;
            for &flag in predicate {
                if flag {
                    kept = ck_add(kept, 1, "eval_ucode_card Subtype")?;
                }
            }
            Ok(kept)
        }
        UCode::Quot { base, equiv_table } => {
            let base_card = eval_ucode_card(base)?;
            let reps = quotient_representatives(base_card, equiv_table)?;
            Ok(reps.len())
        }
        UCode::W { shape, arities, depth_bound } => {
            if *depth_bound > 6 {
                return Err(Refused::DomainBound {
                    param: "depth_bound",
                    given: *depth_bound,
                    max: 6,
                });
            }
            let shape_card = eval_ucode_card(shape)?;
            if arities.len() != shape_card {
                return Err(Refused::InvalidModel {
                    reason: "W arities length must match El(shape) cardinality",
                });
            }
            let mut arity_cards = Vec::with_capacity(shape_card);
            for ar in arities {
                arity_cards.push(eval_ucode_card(ar)?);
            }
            let mut w_card: usize = 0;
            for _step in 0..*depth_bound {
                let mut next_card: usize = 0;
                for &ac in &arity_cards {
                    let exp = ck_u32(ac, "eval_ucode_card W arity u32")?;
                    let branch = ck_pow(w_card, exp, "eval_ucode_card W pow")?;
                    next_card = ck_add(next_card, branch, "eval_ucode_card W sum")?;
                }
                w_card = next_card;
            }
            Ok(w_card)
        }
    }
}

fn cartesian_witness_tuples(
    pools: &[Vec<ElWitness>],
    max_tuples: usize,
) -> Result<Vec<Vec<ElWitness>>, Refused> {
    let mut acc: Vec<Vec<ElWitness>> = vec![Vec::new()];
    for pool in pools {
        if pool.is_empty() {
            return Ok(Vec::new());
        }
        let next_len = ck_mul(acc.len(), pool.len(), "cartesian_witness_tuples len")?;
        if next_len > max_tuples {
            return Err(Refused::DomainBound {
                param: "witness_tuples",
                given: next_len,
                max: max_tuples,
            });
        }
        let mut next = Vec::with_capacity(next_len);
        for prefix in &acc {
            for item in pool {
                let cap = ck_add(prefix.len(), 1, "cartesian tuple cap")?;
                let mut row = Vec::with_capacity(cap);
                row.extend_from_slice(prefix);
                row.push(item.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc)
}

/// Witness-table interpreter producing every concrete inhabitant of `El(c)`
/// up to a cap of `256` elements per decoded carrier.
pub fn eval_ucode_witnesses(c: &UCode) -> Result<Vec<ElWitness>, Refused> {
    const MAX_WITNESSES: usize = 256;
    match c {
        UCode::Empty => Ok(Vec::new()),
        UCode::Unit => Ok(vec![ElWitness::UnitVal]),
        UCode::Floor(k) => {
            if *k > 8 {
                return Err(Refused::DomainBound { param: "floor_card", given: *k, max: 8 });
            }
            let mut out = Vec::with_capacity(*k);
            for i in 0..*k {
                out.push(ElWitness::FloorVal(i));
            }
            Ok(out)
        }
        UCode::Sigma { base, fibres } => {
            let base_elems = eval_ucode_witnesses(base)?;
            if fibres.len() != base_elems.len() {
                return Err(Refused::InvalidModel {
                    reason: "Sigma fibres length must match El(base) witness count",
                });
            }
            let mut out = Vec::new();
            for (idx, fst) in base_elems.iter().enumerate() {
                let f_code = slice_ref(fibres, idx, "eval_ucode_witnesses Sigma fibre")?;
                let snd_elems = eval_ucode_witnesses(f_code)?;
                for snd in snd_elems {
                    let next_len = ck_add(out.len(), 1, "eval_ucode_witnesses Sigma count")?;
                    if next_len > MAX_WITNESSES {
                        return Err(Refused::DomainBound {
                            param: "sigma_witnesses",
                            given: next_len,
                            max: MAX_WITNESSES,
                        });
                    }
                    out.push(ElWitness::SigmaPair(Box::new(fst.clone()), Box::new(snd)));
                }
            }
            Ok(out)
        }
        UCode::Pi { domain, fibres } => {
            let dom_elems = eval_ucode_witnesses(domain)?;
            if fibres.len() != dom_elems.len() {
                return Err(Refused::InvalidModel {
                    reason: "Pi fibres length must match El(domain) witness count",
                });
            }
            let mut pools = Vec::with_capacity(fibres.len());
            for f_code in fibres {
                pools.push(eval_ucode_witnesses(f_code)?);
            }
            let tuples = cartesian_witness_tuples(&pools, MAX_WITNESSES)?;
            let mut out = Vec::with_capacity(tuples.len());
            for row in tuples {
                out.push(ElWitness::PiTable(row));
            }
            Ok(out)
        }
        UCode::Subtype { base, predicate } => {
            let base_elems = eval_ucode_witnesses(base)?;
            if predicate.len() != base_elems.len() {
                return Err(Refused::InvalidModel {
                    reason: "Subtype predicate length must match El(base) witness count",
                });
            }
            let mut out = Vec::new();
            for (idx, elem) in base_elems.into_iter().enumerate() {
                if *slice_ref(predicate, idx, "eval_ucode_witnesses Subtype pred")? {
                    out.push(ElWitness::SubtypeVal(Box::new(elem)));
                }
            }
            Ok(out)
        }
        UCode::Quot { base, equiv_table } => {
            let base_elems = eval_ucode_witnesses(base)?;
            let reps = quotient_representatives(base_elems.len(), equiv_table)?;
            let mut out = Vec::with_capacity(reps.len());
            for rep in reps {
                out.push(ElWitness::QuotClass(rep));
            }
            Ok(out)
        }
        UCode::W { shape, arities, depth_bound } => {
            if *depth_bound > 6 {
                return Err(Refused::DomainBound {
                    param: "depth_bound",
                    given: *depth_bound,
                    max: 6,
                });
            }
            let shape_elems = eval_ucode_witnesses(shape)?;
            if arities.len() != shape_elems.len() {
                return Err(Refused::InvalidModel {
                    reason: "W arities length must match El(shape) witness count",
                });
            }
            let mut arity_sizes = Vec::with_capacity(arities.len());
            for ar in arities {
                arity_sizes.push(eval_ucode_witnesses(ar)?.len());
            }
            let mut prev_trees: Vec<ElWitness> = Vec::new();
            for _step in 0..*depth_bound {
                let mut next_trees: Vec<ElWitness> = Vec::new();
                for (s_idx, &ar_len) in arity_sizes.iter().enumerate() {
                    let pools = vec![prev_trees.clone(); ar_len];
                    let tuples = cartesian_witness_tuples(&pools, MAX_WITNESSES)?;
                    for children in tuples {
                        let next_len =
                            ck_add(next_trees.len(), 1, "eval_ucode_witnesses W count")?;
                        if next_len > MAX_WITNESSES {
                            return Err(Refused::DomainBound {
                                param: "w_witnesses",
                                given: next_len,
                                max: MAX_WITNESSES,
                            });
                        }
                        next_trees.push(ElWitness::WNode { shape_idx: s_idx, children });
                    }
                }
                prev_trees = next_trees;
            }
            Ok(prev_trees)
        }
    }
}

/// Build the host-side carrier table mirroring the outermost former of `c` and
/// construct the canonical two-sided bijection `El(c) <-> HostCarrier`.
pub fn construct_host_bijection(
    c: &UCode,
) -> Result<(Vec<ElWitness>, Vec<HostElement>, CodeBijection), Refused> {
    let el_elems = eval_ucode_witnesses(c)?;
    let mut host_elems = Vec::with_capacity(el_elems.len());
    match c {
        UCode::Empty => {}
        UCode::Unit => {
            host_elems.push(HostElement::HostUnit);
        }
        UCode::Floor(k) => {
            for i in 0..*k {
                host_elems.push(HostElement::HostFloor(i));
            }
        }
        UCode::Sigma { base, fibres } => {
            let base_elems = eval_ucode_witnesses(base)?;
            for (fst_idx, _fst) in base_elems.iter().enumerate() {
                let f_code = slice_ref(fibres, fst_idx, "construct_host_bijection Sigma")?;
                for snd in eval_ucode_witnesses(f_code)? {
                    host_elems.push(HostElement::HostSigma { fst_idx, snd });
                }
            }
        }
        UCode::Pi { domain, fibres } => {
            let dom_elems = eval_ucode_witnesses(domain)?;
            let mut pools = Vec::with_capacity(dom_elems.len());
            for f_code in fibres {
                pools.push(eval_ucode_witnesses(f_code)?);
            }
            for values in cartesian_witness_tuples(&pools, 256)? {
                host_elems.push(HostElement::HostPi { values });
            }
        }
        UCode::Subtype { base, predicate } => {
            let base_elems = eval_ucode_witnesses(base)?;
            for (base_idx, witness) in base_elems.into_iter().enumerate() {
                if *slice_ref(predicate, base_idx, "construct_host_bijection Subtype")? {
                    host_elems.push(HostElement::HostSubtype { base_idx, witness });
                }
            }
        }
        UCode::Quot { base, equiv_table } => {
            let base_elems = eval_ucode_witnesses(base)?;
            for class_rep in quotient_representatives(base_elems.len(), equiv_table)? {
                host_elems.push(HostElement::HostQuot { class_rep });
            }
        }
        UCode::W { shape, arities, depth_bound } => {
            let shape_elems = eval_ucode_witnesses(shape)?;
            let mut arity_sizes = Vec::with_capacity(shape_elems.len());
            for ar in arities {
                arity_sizes.push(eval_ucode_witnesses(ar)?.len());
            }
            let mut prev_trees: Vec<ElWitness> = Vec::new();
            for step in 0..*depth_bound {
                let next_step = ck_add(step, 1, "construct_host_bijection step")?;
                let is_last = next_step == *depth_bound;
                let mut next_trees: Vec<ElWitness> = Vec::new();
                for (tag_idx, &ar_len) in arity_sizes.iter().enumerate() {
                    let pools = vec![prev_trees.clone(); ar_len];
                    for subtrees in cartesian_witness_tuples(&pools, 256)? {
                        if is_last {
                            host_elems.push(HostElement::HostW {
                                tag_idx,
                                subtrees: subtrees.clone(),
                            });
                        }
                        next_trees.push(ElWitness::WNode {
                            shape_idx: tag_idx,
                            children: subtrees,
                        });
                    }
                }
                prev_trees = next_trees;
            }
        }
    }
    if el_elems.len() != host_elems.len() {
        return Err(Refused::InvalidModel {
            reason: "El(c) and HostCarrier lengths diverged",
        });
    }
    let n = el_elems.len();
    let mut forward = Vec::with_capacity(n);
    let mut backward = Vec::with_capacity(n);
    for i in 0..n {
        forward.push(i);
        backward.push(i);
    }
    Ok((el_elems, host_elems, CodeBijection { forward, backward }))
}

/// Verify two-sided inverse laws `backward[forward[x]] == x` and
/// `forward[backward[y]] == y` on a finite [`CodeBijection`].
pub fn is_valid_bijection(bij: &CodeBijection, m: usize, n: usize) -> Result<bool, Refused> {
    if m != n || bij.forward.len() != m || bij.backward.len() != n {
        return Ok(false);
    }
    for x in 0..m {
        let fx = *slice_ref(&bij.forward, x, "is_valid_bijection fx")?;
        if fx >= n {
            return Ok(false);
        }
        let bfx = *slice_ref(&bij.backward, fx, "is_valid_bijection bfx")?;
        if bfx != x {
            return Ok(false);
        }
    }
    for y in 0..n {
        let by = *slice_ref(&bij.backward, y, "is_valid_bijection by")?;
        if by >= m {
            return Ok(false);
        }
        let fby = *slice_ref(&bij.forward, by, "is_valid_bijection fby")?;
        if fby != y {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Count all bijections `{0..m-1} <-> {0..n-1}` (`n!` when `m == n <= 6`, else `0`).
pub fn bijection_count(m: usize, n: usize) -> Result<usize, Refused> {
    if m > 6 {
        return Err(Refused::DomainBound { param: "m", given: m, max: 6 });
    }
    if n > 6 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 6 });
    }
    if m != n {
        return Ok(0);
    }
    ck_factorial(n)
}

/// Generate a bounded catalog of valid `UCode` trees up to depth 3 across
/// floor sizes `0, 1, 2` and verify `NoFloor => |El(c)| <= 1`, witness-table
/// cardinality agreement, and `El(c) <-> HostCarrier` bijection laws.
pub fn code_universe_census() -> Result<CodeUniverseCensusSummary, Refused> {
    let depth0: Vec<UCode> = vec![
        UCode::Empty,
        UCode::Unit,
        UCode::Floor(0),
        UCode::Floor(1),
        UCode::Floor(2),
    ];

    let mut depth1: Vec<UCode> = depth0.clone();
    for b in &depth0 {
        let cb = eval_ucode_card(b)?;
        // Subtype: empty mask and full mask (plus singleton mask when cb == 2)
        depth1.push(UCode::Subtype { base: Box::new(b.clone()), predicate: vec![false; cb] });
        depth1.push(UCode::Subtype { base: Box::new(b.clone()), predicate: vec![true; cb] });
        if cb == 2 {
            depth1.push(UCode::Subtype {
                base: Box::new(b.clone()),
                predicate: vec![true, false],
            });
        }
        // Quot: discrete and coarse
        depth1.push(UCode::Quot {
            base: Box::new(b.clone()),
            equiv_table: discrete_equiv_table(cb)?,
        });
        if cb >= 2 {
            depth1.push(UCode::Quot {
                base: Box::new(b.clone()),
                equiv_table: coarse_equiv_table(cb)?,
            });
        }
        // Homogeneous Sigma (Prod), Pi (Arrow), and bounded W (depth 2)
        for f in &depth0 {
            depth1.push(UCode::Sigma { base: Box::new(b.clone()), fibres: vec![f.clone(); cb] });
            depth1.push(UCode::Pi { domain: Box::new(b.clone()), fibres: vec![f.clone(); cb] });
            depth1.push(UCode::W {
                shape: Box::new(b.clone()),
                arities: vec![f.clone(); cb],
                depth_bound: 2,
            });
        }
    }
    // Dependent heterogeneous Sigma, Pi, and W over Floor(2)
    depth1.push(UCode::Sigma {
        base: Box::new(UCode::Floor(2)),
        fibres: vec![UCode::Unit, UCode::Floor(2)],
    });
    depth1.push(UCode::Pi {
        domain: Box::new(UCode::Floor(2)),
        fibres: vec![UCode::Unit, UCode::Floor(2)],
    });
    depth1.push(UCode::W {
        shape: Box::new(UCode::Floor(2)),
        arities: vec![UCode::Empty, UCode::Unit],
        depth_bound: 3,
    });

    let mut all_codes: Vec<UCode> = depth1.clone();
    // Depth-2 compositions combining depth-1 codes with depth-0 bases/fibres
    for d1 in &depth1 {
        let c1 = eval_ucode_card(d1)?;
        if c1 > 4 {
            continue;
        }
        all_codes.push(UCode::Quot {
            base: Box::new(d1.clone()),
            equiv_table: discrete_equiv_table(c1)?,
        });
        if c1 >= 2 {
            all_codes.push(UCode::Quot {
                base: Box::new(d1.clone()),
                equiv_table: coarse_equiv_table(c1)?,
            });
        }
        all_codes.push(UCode::Subtype {
            base: Box::new(d1.clone()),
            predicate: vec![true; c1],
        });
        for b0 in &depth0 {
            let cb0 = eval_ucode_card(b0)?;
            all_codes.push(UCode::Sigma {
                base: Box::new(b0.clone()),
                fibres: vec![d1.clone(); cb0],
            });
            all_codes.push(UCode::Pi {
                domain: Box::new(b0.clone()),
                fibres: vec![d1.clone(); cb0],
            });
            if c1 <= 2 {
                all_codes.push(UCode::W {
                    shape: Box::new(d1.clone()),
                    arities: vec![b0.clone(); c1],
                    depth_bound: 2,
                });
            }
        }
    }

    let mut strict_no_floor_codes: usize = 0;
    let mut closure_no_floor_codes: usize = 0;
    let mut no_floor_exceeding_one: usize = 0;
    let mut floor_le_one_codes: usize = 0;
    let mut floor_le_one_exceeding_one: usize = 0;
    let mut floor_two_reaching_two_or_more: usize = 0;
    let mut witness_card_mismatches: usize = 0;
    let mut host_bijection_failures: usize = 0;

    for code in &all_codes {
        let card = eval_ucode_card(code)?;
        let (el_elems, host_elems, bij) = construct_host_bijection(code)?;
        if el_elems.len() != card {
            witness_card_mismatches =
                ck_add(witness_card_mismatches, 1, "census witness_card_mismatches")?;
        }
        if !is_valid_bijection(&bij, el_elems.len(), host_elems.len())? {
            host_bijection_failures =
                ck_add(host_bijection_failures, 1, "census host_bijection_failures")?;
        }

        if no_floor_strict(code) {
            strict_no_floor_codes =
                ck_add(strict_no_floor_codes, 1, "census strict_no_floor_codes")?;
        }
        if no_floor(code) {
            closure_no_floor_codes =
                ck_add(closure_no_floor_codes, 1, "census closure_no_floor_codes")?;
            if card > 1 {
                no_floor_exceeding_one =
                    ck_add(no_floor_exceeding_one, 1, "census no_floor_exceeding_one")?;
            }
        }
        let mf = max_floor_arity(code);
        if mf <= 1 {
            floor_le_one_codes = ck_add(floor_le_one_codes, 1, "census floor_le_one_codes")?;
            if card > 1 {
                floor_le_one_exceeding_one = ck_add(
                    floor_le_one_exceeding_one,
                    1,
                    "census floor_le_one_exceeding_one",
                )?;
            }
        } else if card >= 2 {
            floor_two_reaching_two_or_more = ck_add(
                floor_two_reaching_two_or_more,
                1,
                "census floor_two_reaching_two_or_more",
            )?;
        }
    }

    Ok(CodeUniverseCensusSummary {
        total_codes_evaluated: all_codes.len(),
        strict_no_floor_codes,
        closure_no_floor_codes,
        no_floor_exceeding_one,
        floor_le_one_codes,
        floor_le_one_exceeding_one,
        floor_two_reaching_two_or_more,
        witness_card_mismatches,
        host_bijection_failures,
    })
}

// ============================================================================
// 2. W-Tree Succession & Functional Step-Recursion (`DER-14201`)
// ============================================================================

/// Pure well-founded succession tree (`ZeroLeaf` = 0 children, `SuccNode` = 1 child).
/// Zero integer types or numeric operations are used in [`WTree`], [`zero_w`],
/// [`succ_w`], [`step_rec`], or [`add_w`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WTree {
    ZeroLeaf,
    SuccNode(Box<WTree>),
}

/// Origin tree `zero_w` (empty-arity leaf).
pub fn zero_w() -> WTree {
    WTree::ZeroLeaf
}

/// Successor tree `succ_w(n)` (unit-arity node wrapping `n`).
pub fn succ_w(n: WTree) -> WTree {
    WTree::SuccNode(Box::new(n))
}

/// Structural step-recursion `step_rec(c0, step_fn, n)` on [`WTree`], defined by
/// structural pattern matching with zero integer arithmetic.
pub fn step_rec<C, F>(c0: C, step_fn: &F, n: &WTree) -> C
where
    C: Clone,
    F: Fn(&WTree, C) -> C,
{
    match n {
        WTree::ZeroLeaf => c0,
        WTree::SuccNode(prev) => {
            let acc = step_rec(c0, step_fn, prev);
            step_fn(prev, acc)
        }
    }
}

/// Functional addition `add_w(a, b)` on [`WTree`] defined via [`step_rec`] on `b`,
/// using zero integer arithmetic.
pub fn add_w(a: &WTree, b: &WTree) -> WTree {
    step_rec(a.clone(), &|_prev, acc| succ_w(acc), b)
}

/// External comparison bridge: convert bounded `usize` to [`WTree`] up to `max_depth`.
pub fn wtree_from_usize(n: usize, max_depth: usize) -> Result<WTree, Refused> {
    if max_depth > 64 {
        return Err(Refused::DomainBound { param: "max_depth", given: max_depth, max: 64 });
    }
    if n > max_depth {
        return Err(Refused::DomainBound { param: "n", given: n, max: max_depth });
    }
    let mut tree = zero_w();
    for _ in 0..n {
        tree = succ_w(tree);
    }
    Ok(tree)
}

/// External comparison bridge: count `SuccNode` depth of a [`WTree`] via `checked_add`,
/// refusing trees deeper than `max_depth`.
pub fn wtree_to_usize(tree: &WTree, max_depth: usize) -> Result<usize, Refused> {
    if max_depth > 64 {
        return Err(Refused::DomainBound { param: "max_depth", given: max_depth, max: 64 });
    }
    let mut cur = tree;
    let mut depth: usize = 0;
    while let WTree::SuccNode(inner) = cur {
        depth = ck_add(depth, 1, "wtree_to_usize inc")?;
        if depth > max_depth {
            return Err(Refused::DomainBound {
                param: "tree_depth",
                given: depth,
                max: max_depth,
            });
        }
        cur = inner;
    }
    Ok(depth)
}

/// Summary of the `DER-14201` Peano, step-recursion, and `add_w` verification up to `max_depth`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WTreeArithmeticAudit {
    pub max_depth: usize,
    pub trees_checked: usize,
    pub pairs_checked: usize,
    pub triples_checked: usize,
    pub peano_failures: usize,
    pub step_rec_law_failures: usize,
    pub identity_failures: usize,
    pub succ_shift_failures: usize,
    pub comm_failures: usize,
    pub assoc_failures: usize,
    pub cancel_failures: usize,
    pub integer_bridge_mismatches: usize,
}

/// Exhaustively verify Peano laws, `step_rec` computation rules, and `add_w`
/// identity, successor-shift, commutativity, associativity, cancellation, and
/// `checked_add` agreement across all trees of depth `0..=max_depth` (`max_depth <= 10`).
pub fn audit_wtree_peano_and_addition(max_depth: usize) -> Result<WTreeArithmeticAudit, Refused> {
    if max_depth > 10 {
        return Err(Refused::DomainBound { param: "max_depth", given: max_depth, max: 10 });
    }
    let count = ck_add(max_depth, 1, "audit_wtree count")?;
    let conv_cap = ck_mul(max_depth, 3, "audit_wtree conv_cap")?;
    let conv_cap = ck_add(conv_cap, 2, "audit_wtree conv_cap pad")?;

    let mut trees = Vec::with_capacity(count);
    for k in 0..count {
        trees.push(wtree_from_usize(k, max_depth)?);
    }

    let z = zero_w();
    let mut peano_failures: usize = 0;
    let mut step_rec_law_failures: usize = 0;
    let mut identity_failures: usize = 0;
    let mut succ_shift_failures: usize = 0;
    let mut comm_failures: usize = 0;
    let mut assoc_failures: usize = 0;
    let mut cancel_failures: usize = 0;
    let mut integer_bridge_mismatches: usize = 0;

    // Duplicate function `dup(n) = 2 * n` built purely via `step_rec` on `WTree`
    let dup_step = |_prev: &WTree, acc: WTree| succ_w(succ_w(acc));
    if step_rec(z.clone(), &dup_step, &z) != z {
        step_rec_law_failures = ck_add(step_rec_law_failures, 1, "step_rec zero law")?;
    }

    for i in 0..count {
        let ti = slice_ref(&trees, i, "audit_wtree ti")?;
        let si = succ_w(ti.clone());
        if si == z {
            peano_failures = ck_add(peano_failures, 1, "peano succ != zero")?;
        }
        if wtree_to_usize(ti, conv_cap)? != i {
            integer_bridge_mismatches =
                ck_add(integer_bridge_mismatches, 1, "wtree roundtrip")?;
        }
        let lhs_rec = step_rec(z.clone(), &dup_step, &si);
        let rhs_rec = dup_step(ti, step_rec(z.clone(), &dup_step, ti));
        if lhs_rec != rhs_rec {
            step_rec_law_failures = ck_add(step_rec_law_failures, 1, "step_rec succ law")?;
        }
        if add_w(ti, &z) != *ti || add_w(&z, ti) != *ti {
            identity_failures = ck_add(identity_failures, 1, "add_w zero identity")?;
        }
        for j in 0..count {
            let tj = slice_ref(&trees, j, "audit_wtree tj")?;
            let sj = succ_w(tj.clone());
            if (si == sj) != (i == j) {
                peano_failures = ck_add(peano_failures, 1, "peano succ_inj")?;
            }
        }
    }

    let mut pairs_checked: usize = 0;
    let mut triples_checked: usize = 0;

    for i in 0..count {
        let ti = slice_ref(&trees, i, "audit_wtree pair ti")?;
        let si = succ_w(ti.clone());
        for j in 0..count {
            pairs_checked = ck_add(pairs_checked, 1, "audit_wtree pairs_checked")?;
            let tj = slice_ref(&trees, j, "audit_wtree pair tj")?;
            let sj = succ_w(tj.clone());

            let sum_ij = add_w(ti, tj);
            let sum_ji = add_w(tj, ti);
            if sum_ij != sum_ji {
                comm_failures = ck_add(comm_failures, 1, "add_w comm")?;
            }
            if add_w(ti, &sj) != succ_w(sum_ij.clone()) {
                succ_shift_failures = ck_add(succ_shift_failures, 1, "add_w succ_right")?;
            }
            if add_w(&si, tj) != succ_w(sum_ij.clone()) {
                succ_shift_failures = ck_add(succ_shift_failures, 1, "add_w succ_left")?;
            }
            let expected_int = ck_add(i, j, "audit_wtree expected sum")?;
            if wtree_to_usize(&sum_ij, conv_cap)? != expected_int {
                integer_bridge_mismatches =
                    ck_add(integer_bridge_mismatches, 1, "add_w int bridge")?;
            }

            for k in 0..count {
                triples_checked = ck_add(triples_checked, 1, "audit_wtree triples_checked")?;
                let tk = slice_ref(&trees, k, "audit_wtree triple tk")?;
                let left_assoc = add_w(&sum_ij, tk);
                let right_assoc = add_w(ti, &add_w(tj, tk));
                if left_assoc != right_assoc {
                    assoc_failures = ck_add(assoc_failures, 1, "add_w assoc")?;
                }
                let right_cancel_ok = (add_w(ti, tk) == add_w(tj, tk)) == (i == j);
                let left_cancel_ok = (add_w(tk, ti) == add_w(tk, tj)) == (i == j);
                if !right_cancel_ok || !left_cancel_ok {
                    cancel_failures = ck_add(cancel_failures, 1, "add_w cancel")?;
                }
            }
        }
    }

    Ok(WTreeArithmeticAudit {
        max_depth,
        trees_checked: count,
        pairs_checked,
        triples_checked,
        peano_failures,
        step_rec_law_failures,
        identity_failures,
        succ_shift_failures,
        comm_failures,
        assoc_failures,
        cancel_failures,
        integer_bridge_mismatches,
    })
}

/// Summary of functional step-recursion solvability on the 2-state cyclic pointed
/// system `(Bool, false, !)` across finite target algebras `(C, c0, f)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CyclicRecursionCensus {
    pub target_algebras_checked: usize,
    pub non_involutive_at_c0: usize,
    pub non_involutive_with_any_solution: usize,
    pub involutive_at_c0: usize,
    pub involutive_unique_solution_failures: usize,
}

/// Return all functions `h : Bool -> {0..m-1}` (represented as `[h(false), h(true)]`)
/// satisfying `h(false) == c0`, `h(true) == step_f[h(false)]`, and
/// `h(false) == step_f[h(true)]` on the 2-state cycle `(Bool, false, !)`.
pub fn cyclic_two_state_solutions(
    c0: usize,
    step_f: &[usize],
) -> Result<Vec<[usize; 2]>, Refused> {
    let m = step_f.len();
    if m == 0 {
        return Err(Refused::InvalidModel { reason: "target carrier in cyclic check is empty" });
    }
    if m > 8 {
        return Err(Refused::DomainBound { param: "target_size", given: m, max: 8 });
    }
    if c0 >= m {
        return Err(Refused::InvalidModel { reason: "c0 out of range in cyclic check" });
    }
    for &y in step_f {
        if y >= m {
            return Err(Refused::InvalidModel {
                reason: "step_f target out of range in cyclic check",
            });
        }
    }
    let mut sols = Vec::new();
    for h_false in 0..m {
        for h_true in 0..m {
            let sf_false = *slice_ref(step_f, h_false, "cyclic sf_false")?;
            let sf_true = *slice_ref(step_f, h_true, "cyclic sf_true")?;
            if h_false == c0 && h_true == sf_false && h_false == sf_true {
                sols.push([h_false, h_true]);
            }
        }
    }
    Ok(sols)
}

/// Exhaustively check all pointed target step algebras `(C = {0..m-1}, c0, f)` for
/// `m in 1..=4`: whenever `s = f(c0)` has `f(s) != c0`, zero functional solutions
/// exist on `(Bool, false, !)`; whenever `f(s) == c0`, one unique solution exists.
pub fn cyclic_two_state_census() -> Result<CyclicRecursionCensus, Refused> {
    let mut target_algebras_checked: usize = 0;
    let mut non_involutive_at_c0: usize = 0;
    let mut non_involutive_with_any_solution: usize = 0;
    let mut involutive_at_c0: usize = 0;
    let mut involutive_unique_solution_failures: usize = 0;

    for m in 1..=4usize {
        let m_u32 = ck_u32(m, "cyclic_two_state_census m u32")?;
        let total_maps = ck_pow(m, m_u32, "cyclic_two_state_census m^m")?;
        for code in 0..total_maps {
            let mut rem = code;
            let mut step_f = Vec::with_capacity(m);
            for _ in 0..m {
                let d = ck_rem(rem, m, "cyclic map digit")?;
                rem = ck_div(rem, m, "cyclic map quot")?;
                step_f.push(d);
            }
            for c0 in 0..m {
                target_algebras_checked =
                    ck_add(target_algebras_checked, 1, "cyclic target_algebras_checked")?;
                let s = *slice_ref(&step_f, c0, "cyclic s = f(c0)")?;
                let fs = *slice_ref(&step_f, s, "cyclic f(s)")?;
                let sols = cyclic_two_state_solutions(c0, &step_f)?;
                if fs != c0 {
                    non_involutive_at_c0 =
                        ck_add(non_involutive_at_c0, 1, "cyclic non_involutive_at_c0")?;
                    if !sols.is_empty() {
                        non_involutive_with_any_solution = ck_add(
                            non_involutive_with_any_solution,
                            1,
                            "cyclic non_involutive_with_any_solution",
                        )?;
                    }
                } else {
                    involutive_at_c0 = ck_add(involutive_at_c0, 1, "cyclic involutive_at_c0")?;
                    if sols.len() != 1 {
                        involutive_unique_solution_failures = ck_add(
                            involutive_unique_solution_failures,
                            1,
                            "cyclic involutive_unique_solution_failures",
                        )?;
                    }
                }
            }
        }
    }

    Ok(CyclicRecursionCensus {
        target_algebras_checked,
        non_involutive_at_c0,
        non_involutive_with_any_solution,
        involutive_at_c0,
        involutive_unique_solution_failures,
    })
}

// ============================================================================
// 3A. R3 Commuting-Translation Non-Uniqueness Replay (`DER-14202` / `OWE-34`)
// ============================================================================

/// Finite deterministic total step system `step_table[state][event] -> state`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteStepSystem {
    pub num_states: usize,
    pub num_events: usize,
    pub step_table: Vec<Vec<usize>>,
}

/// Finite `MonotoneHost` data (`mu`, `core`) over a [`FiniteStepSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteMonotoneHost {
    pub mu: Vec<usize>,
    pub core: Vec<usize>,
}

/// Finite commuting translation `Sim(g, f)` with `enc[s]` and `tr[s][e]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteSim {
    pub enc: Vec<usize>,
    pub tr: Vec<Vec<Vec<usize>>>,
}

/// Replay report for the `OWE-34` commuting-translation non-uniqueness and
/// run-injective uniqueness checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranslationReplayReport {
    pub host_valid: bool,
    pub sim_direct_valid: bool,
    pub sim_detour_valid: bool,
    pub same_state_encoding: bool,
    pub endpoint_histories_checked: usize,
    pub endpoint_mismatches: usize,
    pub direct_trace_len: usize,
    pub detour_trace_len: usize,
    pub direct_visited_cores: Vec<usize>,
    pub detour_visited_cores: Vec<usize>,
    pub off_image_shared_start_core: bool,
    pub off_image_end_cores_differ: bool,
    pub occ_unique_solutions_per_state: Vec<usize>,
}

/// Validate a [`FiniteStepSystem`] table.
pub fn validate_step_system(sys: &FiniteStepSystem) -> Result<(), Refused> {
    if sys.num_states == 0 || sys.num_events == 0 {
        return Err(Refused::InvalidModel { reason: "step system must have >= 1 state and event" });
    }
    if sys.step_table.len() != sys.num_states {
        return Err(Refused::InvalidModel { reason: "step_table row count mismatch" });
    }
    for s in 0..sys.num_states {
        let row = slice_ref(&sys.step_table, s, "validate_step_system row")?;
        if row.len() != sys.num_events {
            return Err(Refused::InvalidModel { reason: "step_table event count mismatch" });
        }
        for &ns in row {
            if ns >= sys.num_states {
                return Err(Refused::InvalidModel {
                    reason: "step_table target state out of bounds",
                });
            }
        }
    }
    Ok(())
}

/// Replay an event list `events` from `start` in `sys`.
pub fn run_finite_sys(
    sys: &FiniteStepSystem,
    events: &[usize],
    start: usize,
) -> Result<usize, Refused> {
    validate_step_system(sys)?;
    if start >= sys.num_states {
        return Err(Refused::InvalidModel { reason: "run_finite_sys start out of bounds" });
    }
    let mut cur = start;
    for &ev in events {
        let row = slice_ref(&sys.step_table, cur, "run_finite_sys row")?;
        cur = *slice_ref(row, ev, "run_finite_sys event out of bounds")?;
    }
    Ok(cur)
}

/// Collect the sequence of `host.core` values visited along `events` from `start`
/// (including `host.core[start]` and every step state).
pub fn trace_visited_cores(
    sys: &FiniteStepSystem,
    host: &FiniteMonotoneHost,
    events: &[usize],
    start: usize,
) -> Result<Vec<usize>, Refused> {
    validate_step_system(sys)?;
    if host.mu.len() != sys.num_states || host.core.len() != sys.num_states {
        return Err(Refused::InvalidModel { reason: "MonotoneHost vector length mismatch" });
    }
    if start >= sys.num_states {
        return Err(Refused::InvalidModel { reason: "trace_visited_cores start out of bounds" });
    }
    let cap = ck_add(events.len(), 1, "trace_visited_cores cap")?;
    let mut cores = Vec::with_capacity(cap);
    let mut cur = start;
    cores.push(*slice_ref(&host.core, cur, "trace_visited_cores start core")?);
    for &ev in events {
        let row = slice_ref(&sys.step_table, cur, "trace_visited_cores row")?;
        cur = *slice_ref(row, ev, "trace_visited_cores event")?;
        cores.push(*slice_ref(&host.core, cur, "trace_visited_cores step core")?);
    }
    Ok(cores)
}

/// Check `mono` (`mu[s] <= mu[f(s, e)]`) and `keep` (`mu[f(s, e)] == mu[s] -> core[f(s, e)] == core[s]`).
pub fn is_valid_monotone_host(
    sys: &FiniteStepSystem,
    host: &FiniteMonotoneHost,
) -> Result<bool, Refused> {
    validate_step_system(sys)?;
    if host.mu.len() != sys.num_states || host.core.len() != sys.num_states {
        return Err(Refused::InvalidModel { reason: "MonotoneHost vector length mismatch" });
    }
    for s in 0..sys.num_states {
        let mu_s = *slice_ref(&host.mu, s, "is_valid_monotone_host mu_s")?;
        let core_s = *slice_ref(&host.core, s, "is_valid_monotone_host core_s")?;
        let row = slice_ref(&sys.step_table, s, "is_valid_monotone_host row")?;
        for e in 0..sys.num_events {
            let ns = *slice_ref(row, e, "is_valid_monotone_host ns")?;
            let mu_ns = *slice_ref(&host.mu, ns, "is_valid_monotone_host mu_ns")?;
            let core_ns = *slice_ref(&host.core, ns, "is_valid_monotone_host core_ns")?;
            if mu_s > mu_ns {
                return Ok(false);
            }
            if mu_ns == mu_s && core_ns != core_s {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Check the commuting square `run(tgt, tr[s][e], enc[s]) == enc[src(s, e)]` for all `(s, e)`.
pub fn is_valid_sim(
    src: &FiniteStepSystem,
    tgt: &FiniteStepSystem,
    sim: &FiniteSim,
) -> Result<bool, Refused> {
    validate_step_system(src)?;
    validate_step_system(tgt)?;
    if sim.enc.len() != src.num_states || sim.tr.len() != src.num_states {
        return Err(Refused::InvalidModel { reason: "FiniteSim source state length mismatch" });
    }
    for s in 0..src.num_states {
        let enc_s = *slice_ref(&sim.enc, s, "is_valid_sim enc_s")?;
        if enc_s >= tgt.num_states {
            return Err(Refused::InvalidModel { reason: "FiniteSim enc target out of range" });
        }
        let tr_row = slice_ref(&sim.tr, s, "is_valid_sim tr_row")?;
        let src_row = slice_ref(&src.step_table, s, "is_valid_sim src_row")?;
        if tr_row.len() != src.num_events {
            return Err(Refused::InvalidModel { reason: "FiniteSim tr event length mismatch" });
        }
        for e in 0..src.num_events {
            let tr_se = slice_ref(tr_row, e, "is_valid_sim tr_se")?;
            let next_s = *slice_ref(src_row, e, "is_valid_sim next_s")?;
            let enc_next = *slice_ref(&sim.enc, next_s, "is_valid_sim enc_next")?;
            let replayed = run_finite_sys(tgt, tr_se, enc_s)?;
            if replayed != enc_next {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Translate a source history `hist` from `start` via `sim.tr` (`Sim.trHist`).
pub fn translate_history(
    src: &FiniteStepSystem,
    sim: &FiniteSim,
    start: usize,
    hist: &[usize],
) -> Result<Vec<usize>, Refused> {
    validate_step_system(src)?;
    if sim.enc.len() != src.num_states || sim.tr.len() != src.num_states {
        return Err(Refused::InvalidModel { reason: "FiniteSim source state length mismatch" });
    }
    for s in 0..src.num_states {
        let tr_row = slice_ref(&sim.tr, s, "translate_history validate tr_row")?;
        if tr_row.len() != src.num_events {
            return Err(Refused::InvalidModel { reason: "FiniteSim tr event length mismatch" });
        }
    }
    if start >= src.num_states {
        return Err(Refused::InvalidModel { reason: "translate_history start out of bounds" });
    }
    let mut cur = start;
    let mut out = Vec::new();
    for &e in hist {
        let tr_row = slice_ref(&sim.tr, cur, "translate_history tr_row")?;
        let tr_se = slice_ref(tr_row, e, "translate_history tr_se")?;
        let next_len = ck_add(out.len(), tr_se.len(), "translate_history len")?;
        if next_len > 64 {
            return Err(Refused::DomainBound {
                param: "translated_history_len",
                given: next_len,
                max: 64,
            });
        }
        out.extend_from_slice(tr_se);
        let src_row = slice_ref(&src.step_table, cur, "translate_history src_row")?;
        cur = *slice_ref(src_row, e, "translate_history next_s")?;
    }
    Ok(out)
}

/// Replay the `OWE-34` branching monotone-host non-uniqueness fixture alongside the
/// run-injective `occStep` unique-selection check on bounded histories `<= 4`.
pub fn replay_owe34_translation_checks() -> Result<TranslationReplayReport, Refused> {
    // Source: 2 states {0, 1}, 2 events {0, 1}: event 0 advances 0 -> 1 (1 -> 1), event 1 idles.
    let src = FiniteStepSystem {
        num_states: 2,
        num_events: 2,
        step_table: vec![vec![1, 0], vec![1, 1]],
    };
    // Target monotone host: 5 states {0..4}, 2 events {0, 1}.
    // State 3 is off-image and shares core[3] == core[0] == 10.
    let tgt = FiniteStepSystem {
        num_states: 5,
        num_events: 2,
        step_table: vec![
            vec![2, 1], // 0 (mu=0, core=10): ev0 -> 2 (mu=2, core=30), ev1 -> 1 (mu=1, core=20)
            vec![2, 2], // 1 (mu=1, core=20): ev0/1 -> 2 (mu=2, core=30)
            vec![2, 2], // 2 (mu=2, core=30): absorbing
            vec![2, 4], // 3 (mu=0, core=10): ev0 -> 2 (core=30), ev1 -> 4 (core=40)
            vec![4, 4], // 4 (mu=2, core=40): absorbing
        ],
    };
    let host = FiniteMonotoneHost {
        mu: vec![0, 1, 2, 0, 2],
        core: vec![10, 20, 30, 10, 40],
    };

    // Two commuting translations sharing the exact same state encoding enc = [0, 2]:
    // - sim_direct translates (s=0, e=0) by [0] (1 target step)
    // - sim_detour translates (s=0, e=0) by [1, 0] (2 target steps through state 1, core 20)
    let sim_direct = FiniteSim {
        enc: vec![0, 2],
        tr: vec![vec![vec![0], vec![]], vec![vec![], vec![]]],
    };
    let sim_detour = FiniteSim {
        enc: vec![0, 2],
        tr: vec![vec![vec![1, 0], vec![]], vec![vec![0], vec![]]],
    };

    let host_valid = is_valid_monotone_host(&tgt, &host)?;
    let sim_direct_valid = is_valid_sim(&src, &tgt, &sim_direct)?;
    let sim_detour_valid = is_valid_sim(&src, &tgt, &sim_detour)?;
    let same_state_encoding = sim_direct.enc == sim_detour.enc;

    // Enumerate all source histories of length 0..=4 over 2 events (1 + 2 + 4 + 8 + 16 = 31 per start state)
    let mut endpoint_histories_checked: usize = 0;
    let mut endpoint_mismatches: usize = 0;
    for len in 0..=4usize {
        let len_u32 = ck_u32(len, "owe34 hist len u32")?;
        let total = ck_pow(2, len_u32, "owe34 hist 2^len")?;
        for mask in 0..total {
            let mask_u32 = ck_u32(mask, "owe34 hist mask u32")?;
            let mut hist = Vec::with_capacity(len);
            for bit in 0..len {
                let bit_u32 = ck_u32(bit, "owe34 bit u32")?;
                let sh = ck_shr_u32(mask_u32, bit_u32, "owe34 shr")?;
                hist.push(ck_usize_from_u32(sh & 1, "owe34 event bit")?);
            }
            for s in 0..src.num_states {
                endpoint_histories_checked =
                    ck_add(endpoint_histories_checked, 1, "owe34 endpoint_histories_checked")?;
                let enc_s = *slice_ref(&sim_direct.enc, s, "owe34 enc_s")?;
                let th1 = translate_history(&src, &sim_direct, s, &hist)?;
                let th2 = translate_history(&src, &sim_detour, s, &hist)?;
                let end1 = run_finite_sys(&tgt, &th1, enc_s)?;
                let end2 = run_finite_sys(&tgt, &th2, enc_s)?;
                if end1 != end2 {
                    endpoint_mismatches =
                        ck_add(endpoint_mismatches, 1, "owe34 endpoint_mismatches")?;
                }
            }
        }
    }

    let direct_tr00 = slice_ref(slice_ref(&sim_direct.tr, 0, "d row0")?, 0, "d tr00")?;
    let detour_tr00 = slice_ref(slice_ref(&sim_detour.tr, 0, "t row0")?, 0, "t tr00")?;
    let direct_visited_cores = trace_visited_cores(&tgt, &host, direct_tr00, 0)?;
    let detour_visited_cores = trace_visited_cores(&tgt, &host, detour_tr00, 0)?;

    // Off-image state x = 3 shares core[3] == core[enc(0)] == 10, yet replaying tr(0, 0) diverges in core
    let core_enc0 = *slice_ref(&host.core, 0, "owe34 core[0]")?;
    let core_x3 = *slice_ref(&host.core, 3, "owe34 core[3]")?;
    let off_end1 = run_finite_sys(&tgt, direct_tr00, 3)?;
    let off_end2 = run_finite_sys(&tgt, detour_tr00, 3)?;
    let off_core1 = *slice_ref(&host.core, off_end1, "owe34 off_core1")?;
    let off_core2 = *slice_ref(&host.core, off_end2, "owe34 off_core2")?;

    // Run-injective uniqueness check on `occStep` (list append over {0, 1}) for `counterSim`:
    // enc(n) = vec![0; n]; target is enc(n + 1) = vec![0; n + 1]. Check all 31 candidate
    // event lists tr of length 0..=4 for n in 0..=3: only tr = [0] satisfies enc(n) ++ tr == enc(n + 1).
    let mut occ_unique_solutions_per_state = Vec::with_capacity(4);
    for n in 0..=3usize {
        let enc_n = vec![0usize; n];
        let n_plus_1 = ck_add(n, 1, "occ n+1")?;
        let enc_next = vec![0usize; n_plus_1];
        let mut valid_trs: usize = 0;
        for len in 0..=4usize {
            let len_u32 = ck_u32(len, "occ len u32")?;
            let total = ck_pow(2, len_u32, "occ 2^len")?;
            for mask in 0..total {
                let mask_u32 = ck_u32(mask, "occ mask u32")?;
                let out_cap = ck_add(enc_n.len(), len, "occ out_cap")?;
                let mut replayed = Vec::with_capacity(out_cap);
                replayed.extend_from_slice(&enc_n);
                for bit in 0..len {
                    let bit_u32 = ck_u32(bit, "occ bit u32")?;
                    let sh = ck_shr_u32(mask_u32, bit_u32, "occ shr")?;
                    replayed.push(ck_usize_from_u32(sh & 1, "occ ev")?);
                }
                if replayed == enc_next {
                    valid_trs = ck_add(valid_trs, 1, "occ valid_trs")?;
                }
            }
        }
        occ_unique_solutions_per_state.push(valid_trs);
    }

    Ok(TranslationReplayReport {
        host_valid,
        sim_direct_valid,
        sim_detour_valid,
        same_state_encoding,
        endpoint_histories_checked,
        endpoint_mismatches,
        direct_trace_len: direct_tr00.len(),
        detour_trace_len: detour_tr00.len(),
        direct_visited_cores,
        detour_visited_cores,
        off_image_shared_start_core: core_enc0 == core_x3,
        off_image_end_cores_differ: off_core1 != off_core2,
        occ_unique_solutions_per_state,
    })
}

// ============================================================================
// 3B. R3 Pair-Record to Aggregate-Totals Replay (`DER-14202` / `OWE-35`)
// ============================================================================

/// Two-relation tag (`Rel.r` vs `Rel.s`) of `PairExcessCost` and `FeedbackRecordCost`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel16 {
    R,
    S,
}

/// Asserted pair atom `x q y` of `PairExcessCost`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Atom16 {
    pub q: Rel16,
    pub x: usize,
    pub y: usize,
}

/// Pair-record state `RSt` of `FeedbackRecordCost` (`n` terms, atom list `atoms`,
/// leftover pair list `leftovers`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RSt16 {
    pub n: usize,
    pub atoms: Vec<Atom16>,
    pub leftovers: Vec<(usize, usize)>,
}

/// Aggregate count state `(n, r, s, l)` of the DER-70 aggregate-count module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregateTotals {
    pub n: usize,
    pub r: usize,
    pub s: usize,
    pub l: usize,
}

/// Tag classifying the five constructors of `Step16`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step16Kind {
    AddTerm,
    AddAssertion,
    Remove,
    RestoreLeftover,
    Identify,
}

/// Summary of the bounded `OWE-35` `RSt -> Totals` homomorphism and boundary census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordTotalsCensusSummary {
    pub states_checked: usize,
    pub transitions_checked: usize,
    pub add_term_steps: usize,
    pub add_assertion_steps: usize,
    pub remove_steps: usize,
    pub restore_leftover_steps: usize,
    pub identify_steps: usize,
    pub potential_mismatches: usize,
    pub mass_mismatches: usize,
    pub aggregate_step_failures: usize,
    pub step_potential_unit_failures: usize,
    pub mass_monotonicity_failures: usize,
}

/// Delete the first occurrence of `target` in `xs` (`PairExcessCost.del`).
pub fn del_first<T: PartialEq + Clone>(target: &T, xs: &[T]) -> Vec<T> {
    let mut removed = false;
    let mut out = Vec::with_capacity(xs.len());
    for item in xs {
        if !removed && item == target {
            removed = true;
        } else {
            out.push(item.clone());
        }
    }
    out
}

/// Exact mirror of `PairExcessCost.glue n u v w`:
/// `v` maps onto `u`, and the top index `n - 1` (if distinct from `v`) moves into `v`.
pub fn glue_term(n: usize, u: usize, v: usize, w: usize) -> Result<usize, Refused> {
    let top = ck_sub(n, 1, "glue_term n - 1")?;
    let merged = if w == v { u } else { w };
    if merged == top {
        Ok(v)
    } else {
        Ok(merged)
    }
}

/// Check `RSt.WF`: every atom and recorded leftover pair lies in `{0..n-1}^2`.
pub fn rst_is_wf(s: &RSt16) -> bool {
    s.atoms.iter().all(|a| a.x < s.n && a.y < s.n)
        && s.leftovers.iter().all(|&(x, y)| x < s.n && y < s.n)
}

/// Compute `RSt.potential(s) = n + |atoms| + 2 * |leftovers|` via checked arithmetic.
pub fn rst_potential(s: &RSt16) -> Result<usize, Refused> {
    let size = ck_add(s.n, s.atoms.len(), "rst_potential size")?;
    let two_l = ck_mul(2, s.leftovers.len(), "rst_potential 2*l")?;
    ck_add(size, two_l, "rst_potential total")
}

/// Compute `RSt.mass(s) = |atoms| + |leftovers|` via checked arithmetic.
pub fn rst_mass(s: &RSt16) -> Result<usize, Refused> {
    ck_add(s.atoms.len(), s.leftovers.len(), "rst_mass")
}

/// Project `s : RSt16` to [`AggregateTotals`] (`n`, `r`-count, `s`-count, leftover length).
pub fn totals_of_rst(s: &RSt16) -> Result<AggregateTotals, Refused> {
    let mut r_cnt: usize = 0;
    let mut s_cnt: usize = 0;
    for atom in &s.atoms {
        match atom.q {
            Rel16::R => {
                r_cnt = ck_add(r_cnt, 1, "totals_of_rst r")?;
            }
            Rel16::S => {
                s_cnt = ck_add(s_cnt, 1, "totals_of_rst s")?;
            }
        }
    }
    Ok(AggregateTotals { n: s.n, r: r_cnt, s: s_cnt, l: s.leftovers.len() })
}

/// Compute `Totals.potential(t) = n + r + s + 2 * l` via checked arithmetic.
pub fn totals_potential(t: &AggregateTotals) -> Result<usize, Refused> {
    let nr = ck_add(t.n, t.r, "totals_potential n+r")?;
    let nrs = ck_add(nr, t.s, "totals_potential +s")?;
    let two_l = ck_mul(2, t.l, "totals_potential 2*l")?;
    ck_add(nrs, two_l, "totals_potential +2*l")
}

/// Compute `Totals.mass(t) = r + s + l` via checked arithmetic.
pub fn totals_mass(t: &AggregateTotals) -> Result<usize, Refused> {
    let rs = ck_add(t.r, t.s, "totals_mass r+s")?;
    ck_add(rs, t.l, "totals_mass +l")
}

/// Check whether `(a, b)` is one of the eight aggregate `Step` transitions of DER-70:
/// `term`, `addR`, `addS`, `removeR`, `removeS`, `restoreR`, `restoreS`, or `identify`.
pub fn is_aggregate_step(a: &AggregateTotals, b: &AggregateTotals) -> Result<bool, Refused> {
    let an1 = ck_add(a.n, 1, "agg an+1")?;
    let ar1 = ck_add(a.r, 1, "agg ar+1")?;
    let as1 = ck_add(a.s, 1, "agg as+1")?;
    let al1 = ck_add(a.l, 1, "agg al+1")?;
    let bn1 = ck_add(b.n, 1, "agg bn+1")?;
    let br1 = ck_add(b.r, 1, "agg br+1")?;
    let bs1 = ck_add(b.s, 1, "agg bs+1")?;
    let bl1 = ck_add(b.l, 1, "agg bl+1")?;

    // 1. term: (n, r, s, l) -> (n+1, r, s, l)
    let is_term = b.n == an1 && b.r == a.r && b.s == a.s && b.l == a.l;
    // 2. addR: (n, r, s, l) -> (n, r+1, s, l)
    let is_add_r = b.n == a.n && b.r == ar1 && b.s == a.s && b.l == a.l;
    // 3. addS: (n, r, s, l) -> (n, r, s+1, l)
    let is_add_s = b.n == a.n && b.r == a.r && b.s == as1 && b.l == a.l;
    // 4. removeR: (n, r+1, s, l) -> (n, r, s, l+1)
    let is_rem_r = b.n == a.n && a.r == br1 && b.s == a.s && b.l == al1;
    // 5. removeS: (n, r, s+1, l) -> (n, r, s, l+1)
    let is_rem_s = b.n == a.n && b.r == a.r && a.s == bs1 && b.l == al1;
    // 6. restoreR: (n, r, s, l+1) -> (n, r+1, s, l)
    let is_res_r = b.n == a.n && b.r == ar1 && b.s == a.s && a.l == bl1;
    // 7. restoreS: (n, r, s, l+1) -> (n, r, s+1, l)
    let is_res_s = b.n == a.n && b.r == a.r && b.s == as1 && a.l == bl1;
    // 8. identify: (n+1, r, s, l) -> (n, r, s, l)
    let is_ident = a.n == bn1 && b.r == a.r && b.s == a.s && b.l == a.l;

    Ok(is_term
        || is_add_r
        || is_add_s
        || is_rem_r
        || is_rem_s
        || is_res_r
        || is_res_s
        || is_ident)
}

/// Enumerate every enabled `Step16` transition `(kind, next_state)` from `s`
/// matching all five constructors of `FeedbackRecordCost.Step16`.
pub fn enabled_step16_transitions(s: &RSt16) -> Result<Vec<(Step16Kind, RSt16)>, Refused> {
    if s.n > 6 {
        return Err(Refused::DomainBound { param: "n", given: s.n, max: 6 });
    }
    let mut out = Vec::new();

    // 1. addTerm
    let n_plus_1 = ck_add(s.n, 1, "step16 addTerm n+1")?;
    out.push((
        Step16Kind::AddTerm,
        RSt16 { n: n_plus_1, atoms: s.atoms.clone(), leftovers: s.leftovers.clone() },
    ));

    // 2. addAssertion (for every q in {R, S} and x, y < n)
    for q in [Rel16::R, Rel16::S] {
        for x in 0..s.n {
            for y in 0..s.n {
                let atom = Atom16 { q, x, y };
                let cap = ck_add(s.atoms.len(), 1, "step16 addAssertion cap")?;
                let mut atoms = Vec::with_capacity(cap);
                atoms.push(atom);
                atoms.extend_from_slice(&s.atoms);
                out.push((
                    Step16Kind::AddAssertion,
                    RSt16 { n: s.n, atoms, leftovers: s.leftovers.clone() },
                ));
            }
        }
    }

    // 3. remove (for each atom present in s.atoms)
    for atom in &s.atoms {
        let atoms = del_first(atom, &s.atoms);
        let cap = ck_add(s.leftovers.len(), 1, "step16 remove cap")?;
        let mut leftovers = Vec::with_capacity(cap);
        leftovers.push((atom.x, atom.y));
        leftovers.extend_from_slice(&s.leftovers);
        out.push((Step16Kind::Remove, RSt16 { n: s.n, atoms, leftovers }));
    }

    // 4. restoreLeftover (`Step16.admitLeftover` in Lean, for each (x, y) in s.leftovers and q in {R, S})
    for &(x, y) in &s.leftovers {
        for q in [Rel16::R, Rel16::S] {
            let cap = ck_add(s.atoms.len(), 1, "step16 restore cap")?;
            let mut atoms = Vec::with_capacity(cap);
            atoms.push(Atom16 { q, x, y });
            atoms.extend_from_slice(&s.atoms);
            let leftovers = del_first(&(x, y), &s.leftovers);
            out.push((Step16Kind::RestoreLeftover, RSt16 { n: s.n, atoms, leftovers }));
        }
    }

    // 5. identify (for all u < n, v < n with u != v)
    for u in 0..s.n {
        for v in 0..s.n {
            if u == v {
                continue;
            }
            let n_minus_1 = ck_sub(s.n, 1, "step16 identify n-1")?;
            let mut atoms = Vec::with_capacity(s.atoms.len());
            for a in &s.atoms {
                let gx = glue_term(s.n, u, v, a.x)?;
                let gy = glue_term(s.n, u, v, a.y)?;
                atoms.push(Atom16 { q: a.q, x: gx, y: gy });
            }
            let mut leftovers = Vec::with_capacity(s.leftovers.len());
            for &(px, py) in &s.leftovers {
                let gx = glue_term(s.n, u, v, px)?;
                let gy = glue_term(s.n, u, v, py)?;
                leftovers.push((gx, gy));
            }
            out.push((Step16Kind::Identify, RSt16 { n: n_minus_1, atoms, leftovers }));
        }
    }

    Ok(out)
}

fn bounded_atom_lists(n: usize, max_len: usize) -> Result<Vec<Vec<Atom16>>, Refused> {
    let mut alphabet = Vec::new();
    for q in [Rel16::R, Rel16::S] {
        for x in 0..n {
            for y in 0..n {
                alphabet.push(Atom16 { q, x, y });
            }
        }
    }
    let mut lists: Vec<Vec<Atom16>> = vec![Vec::new()];
    let mut cur_layer: Vec<Vec<Atom16>> = vec![Vec::new()];
    for _len in 0..max_len {
        if alphabet.is_empty() {
            break;
        }
        let next_cap = ck_mul(cur_layer.len(), alphabet.len(), "bounded_atom_lists cap")?;
        let mut next_layer = Vec::with_capacity(next_cap);
        for prefix in &cur_layer {
            for atom in &alphabet {
                let row_cap = ck_add(prefix.len(), 1, "bounded_atom_lists row_cap")?;
                let mut row = Vec::with_capacity(row_cap);
                row.extend_from_slice(prefix);
                row.push(*atom);
                lists.push(row.clone());
                next_layer.push(row);
            }
        }
        cur_layer = next_layer;
    }
    Ok(lists)
}

fn bounded_pair_lists(n: usize, max_len: usize) -> Result<Vec<Vec<(usize, usize)>>, Refused> {
    let mut alphabet = Vec::new();
    for x in 0..n {
        for y in 0..n {
            alphabet.push((x, y));
        }
    }
    let mut lists: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
    let mut cur_layer: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
    for _len in 0..max_len {
        if alphabet.is_empty() {
            break;
        }
        let next_cap = ck_mul(cur_layer.len(), alphabet.len(), "bounded_pair_lists cap")?;
        let mut next_layer = Vec::with_capacity(next_cap);
        for prefix in &cur_layer {
            for &pair in &alphabet {
                let row_cap = ck_add(prefix.len(), 1, "bounded_pair_lists row_cap")?;
                let mut row = Vec::with_capacity(row_cap);
                row.extend_from_slice(prefix);
                row.push(pair);
                lists.push(row.clone());
                next_layer.push(row);
            }
        }
        cur_layer = next_layer;
    }
    Ok(lists)
}

/// Exhaustively check `totals_of_rst` homomorphism, `potential` equality, `mass`
/// equality, unit-step potential movement, and mass monotonicity across bounded
/// well-formed and non-well-formed `RSt16` configurations (`n in 0..=3`), covering
/// all five `Step16` constructors including multi-atom `Identify`.
pub fn record_totals_census() -> Result<RecordTotalsCensusSummary, Refused> {
    let mut states: Vec<RSt16> = Vec::new();
    for n in 0..=3usize {
        let max_a = if n <= 2 { 2 } else { 2 };
        let max_l = if n <= 2 { 2 } else { 1 };
        let atom_lists = bounded_atom_lists(n, max_a)?;
        let pair_lists = bounded_pair_lists(n, max_l)?;
        for atoms in &atom_lists {
            for leftovers in &pair_lists {
                states.push(RSt16 {
                    n,
                    atoms: atoms.clone(),
                    leftovers: leftovers.clone(),
                });
            }
        }
    }
    // Include explicit non-WF states (`n = 2` with out-of-range coordinates) because
    // `Step16` constructors carry their own membership/bound witnesses without `RSt.WF`.
    states.push(RSt16 {
        n: 2,
        atoms: vec![Atom16 { q: Rel16::R, x: 4, y: 0 }, Atom16 { q: Rel16::S, x: 1, y: 1 }],
        leftovers: vec![(3, 1)],
    });

    let mut transitions_checked: usize = 0;
    let mut add_term_steps: usize = 0;
    let mut add_assertion_steps: usize = 0;
    let mut remove_steps: usize = 0;
    let mut restore_leftover_steps: usize = 0;
    let mut identify_steps: usize = 0;
    let mut potential_mismatches: usize = 0;
    let mut mass_mismatches: usize = 0;
    let mut aggregate_step_failures: usize = 0;
    let mut step_potential_unit_failures: usize = 0;
    let mut mass_monotonicity_failures: usize = 0;

    for s in &states {
        let tot_s = totals_of_rst(s)?;
        let pot_s = rst_potential(s)?;
        let mass_s = rst_mass(s)?;
        if totals_potential(&tot_s)? != pot_s {
            potential_mismatches = ck_add(potential_mismatches, 1, "census pot_s")?;
        }
        if totals_mass(&tot_s)? != mass_s {
            mass_mismatches = ck_add(mass_mismatches, 1, "census mass_s")?;
        }

        for (kind, t) in enabled_step16_transitions(s)? {
            transitions_checked = ck_add(transitions_checked, 1, "census transitions_checked")?;
            match kind {
                Step16Kind::AddTerm => {
                    add_term_steps = ck_add(add_term_steps, 1, "census add_term")?;
                }
                Step16Kind::AddAssertion => {
                    add_assertion_steps = ck_add(add_assertion_steps, 1, "census add_assertion")?;
                }
                Step16Kind::Remove => {
                    remove_steps = ck_add(remove_steps, 1, "census remove")?;
                }
                Step16Kind::RestoreLeftover => {
                    restore_leftover_steps =
                        ck_add(restore_leftover_steps, 1, "census restore_leftover")?;
                }
                Step16Kind::Identify => {
                    identify_steps = ck_add(identify_steps, 1, "census identify")?;
                }
            }

            let tot_t = totals_of_rst(&t)?;
            let pot_t = rst_potential(&t)?;
            let mass_t = rst_mass(&t)?;

            if totals_potential(&tot_t)? != pot_t {
                potential_mismatches = ck_add(potential_mismatches, 1, "census pot_t")?;
            }
            if totals_mass(&tot_t)? != mass_t {
                mass_mismatches = ck_add(mass_mismatches, 1, "census mass_t")?;
            }
            if !is_aggregate_step(&tot_s, &tot_t)? {
                aggregate_step_failures =
                    ck_add(aggregate_step_failures, 1, "census aggregate_step_failures")?;
            }
            let pot_s_plus_1 = ck_add(pot_s, 1, "census pot_s+1")?;
            let pot_t_plus_1 = ck_add(pot_t, 1, "census pot_t+1")?;
            if pot_t != pot_s_plus_1 && pot_t_plus_1 != pot_s {
                step_potential_unit_failures = ck_add(
                    step_potential_unit_failures,
                    1,
                    "census step_potential_unit_failures",
                )?;
            }
            if mass_s > mass_t {
                mass_monotonicity_failures = ck_add(
                    mass_monotonicity_failures,
                    1,
                    "census mass_monotonicity_failures",
                )?;
            }
        }
    }

    Ok(RecordTotalsCensusSummary {
        states_checked: states.len(),
        transitions_checked,
        add_term_steps,
        add_assertion_steps,
        remove_steps,
        restore_leftover_steps,
        identify_steps,
        potential_mismatches,
        mass_mismatches,
        aggregate_step_failures,
        step_potential_unit_failures,
        mass_monotonicity_failures,
    })
}
