//! DER-16220 (`CYCLOTOMICCHARTS`).
//!
//! Finite census of `lean4/FiniteToContinuum/CyclotomicCharts.lean`.
//! The Lean file is unchanged. Every `CommRing`, every chart,
//! `RationalHost`, `common_readouts`, `galois_readouts`, and every word
//! stay in Lean. This census does not build a rational host. No floating
//! value is formed. The element 2 is the ring element `1 + 1`, not a
//! float square root. Overflow is a failed check, not a wrapped success.
//!
//! Task: on integers `x` from -3 through 3, check `eval` of `power n`
//! equals `x^n` for `n` from 0 through 8, and check `eval` of `sub` on
//! each such power and on `realGenerator` when the substituted term is
//! an integer constant from -2 through 2 or `var`. Record that at
//! `x = 1`, `(1 + 1^7)^2 = 4`, not 2. Check that integer charts of the
//! constants from -8 through 8 are injective at the one integer point 0.
//! Record that modulo 5 the constants 0 and 5 agree, so that injectivity
//! fails. On the 25-element product from DER-16216, parameter 2, with
//! `r = (0, 1)`, and for exponents `k` from 0 through 16 only, check
//! `r^k = 1` exactly when 8 divides `k`, check `r^4 = -1`, and check
//! `(r + r^7)^2 = 2` with 2 nonzero. Check that none of the 5 residues
//! is a primitive eighth root on that exponent window. For `a` in
//! `{1, 3, 5, 7}`, check that `r^a` has the same order-8 pattern on
//! exponents 0 through 16, and that applying the power `a` twice
//! returns `r`, using `a*a = 1 + 8*k`. On the 625-element stage, pairs
//! of those pairs with parameter `r`, let `s = (0, 1)`. Check `s^k = 1`
//! for `k` from 0 through 16 exactly at `k = 0` and `k = 16`, and check
//! `(s^a)^2 = (s^2)^a` for those four exponents. Do not scan the 625
//! products.
//!
//! Comparison class: integer points -3 through 3, powers 0 through 8,
//! substituents the constants -2 through 2 and `var`, constant charts
//! -8 through 8 at the point 0, residues modulo 5, the 25-element
//! product, and exponents 0 through 16. The Galois exponents are only
//! 1, 3, 5, and 7. The 625-element stage is not a product table. An
//! integer point outside -3 through 3 is not a power row. A constant
//! outside -8 through 8 is not a chart row. An exponent above 16 is not
//! a row. The exponent 2 is not a Galois row. A rational host is not a
//! row. A word is not a row.
//!
//! Cost: 63 power rows, 420 substitution rows, 1 square at `x = 1`,
//! 17 constant charts, 136 separated pairs, 1 modulo-5 agreement,
//! 17 powers of `r`, 1 fourth-power row, 1 square-two row, 85 residue
//! powers, 0 residue eighth roots, 68 Galois power rows, 4 double
//! applications, 17 powers of `s`, 4 exponent-commutation rows, and
//! 0 stage-2 products. The named stage-2 carrier is `25 * 25 = 625`.

/// Integer points in the power and substitution class.
pub const X_MIN: i128 = -3;

/// Integer points in the power and substitution class.
pub const X_MAX: i128 = 3;

/// How many integers lie from -3 through 3.
pub const X_COUNT: u32 = 7;

/// Largest power in the class.
pub const POWER_MAX: u32 = 8;

/// Powers `n` from 0 through 8.
pub const POWER_COUNT: u32 = 9;

/// `eval` of `power n` against `x^n`. `7 * 9`.
pub const POWER_ROWS: u32 = 63;

/// Substituent constants from -2 through 2, plus `var`.
pub const SUB_TERM_COUNT: u32 = 6;

/// Targets: nine powers and `realGenerator`.
pub const SUB_TARGET_COUNT: u32 = 10;

/// Substitution rows. `7 * 6 * 10`.
pub const SUB_ROWS: u32 = 420;

/// One recorded square at the integer 1.
pub const ONE_SQUARE_ROWS: u32 = 1;

/// Value of `(1 + 1^7)^2` at that point.
pub const ONE_SQUARE: i128 = 4;

/// Smallest constant chart in the class.
pub const CHART_MIN: i128 = -8;

/// Largest constant chart in the class.
pub const CHART_MAX: i128 = 8;

/// The one integer point at which the constant charts are read.
pub const CHART_POINT: i128 = 0;

/// Constants from -8 through 8.
pub const CHART_COUNT: u32 = 17;

/// Unordered distinct pairs among those constants. `17 * 16 / 2`.
pub const CHART_PAIRS: u32 = 136;

/// Recorded agreement of the casts of 0 and 5 modulo 5.
pub const MOD5_AGREEMENTS: u32 = 1;

/// Modulus of the five residues.
pub const MODULUS: u8 = 5;

/// Largest exponent in the class.
pub const EXP_MAX: u32 = 16;

/// Exponents `k` from 0 through 16.
pub const EXP_COUNT: u32 = 17;

/// Powers of `r` in that window.
pub const R_POWER_ROWS: u32 = 17;

/// Exponents in the window that 8 divides: 0, 8, and 16.
pub const ORDER8_HITS: u32 = 3;

/// Residue power rows. `5 * 17`.
pub const RESIDUE_POWER_ROWS: u32 = 85;

/// Galois exponents in the class.
pub const GALOIS_COUNT: u32 = 4;

/// Order-8 rows for those four powers of `r`. `4 * 17`.
pub const GALOIS_POWER_ROWS: u32 = 68;

/// Double applications, one per Galois exponent.
pub const GALOIS_DOUBLE_ROWS: u32 = 4;

/// Stage-1 carrier. Pairs of residues. Not scanned again here.
pub const STAGE1: u32 = 25;

/// Named stage-2 carrier. `25 * 25`. Not a product scan.
pub const STAGE2: u32 = 625;

/// Powers of `s` in the exponent window.
pub const STAGE2_POWER_ROWS: u32 = 17;

/// Exponents in the window at which `s^k = 1`: 0 and 16.
pub const STAGE2_ONE_HITS: u32 = 2;

/// Rows of `(s^a)^2 = (s^2)^a`.
pub const STAGE2_COMMUTE_ROWS: u32 = 4;

/// `(a, k)` with `a*a = 1 + 8*k`, for `a` in `{1, 3, 5, 7}`.
const GALOIS: [(u32, u32); 4] = [(1, 0), (3, 1), (5, 3), (7, 6)];

/// Counts from one pass. A `false` flag is part of the result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    /// Power rows on the integer class.
    pub power_rows: u32,
    /// Substitution rows on that class.
    pub sub_rows: u32,
    /// `(1 + 1^7)^2` at `x = 1`.
    pub one_square: i128,
    /// Whether that square equals 2.
    pub one_square_is_two: bool,
    /// Constant charts read at the one integer point.
    pub chart_values: u32,
    /// Distinct pairs separated at that point.
    pub chart_pairs: u32,
    /// Whether the integer values of 0 and 5 differ.
    pub chart_zero_ne_five: bool,
    /// Whether the casts of 0 and 5 agree modulo 5.
    pub mod5_zero_eq_five: bool,
    /// Whether that agreement was treated as injectivity.
    pub mod5_injective: bool,
    /// Powers of `r` that were read.
    pub r_power_rows: u32,
    /// How many of those powers equal 1.
    pub r_one_hits: u32,
    /// Whether `r^4 = -1`.
    pub r_fourth_is_minus_one: bool,
    /// Whether `(r + r^7)^2` is the ring element 2.
    pub sqrt_two_is_ring_two: bool,
    /// Whether that ring element is nonzero.
    pub ring_two_nonzero: bool,
    /// Residue powers that were read.
    pub residue_power_rows: u32,
    /// Residues whose window is the order-8 pattern.
    pub residue_eighth_roots: u32,
    /// Galois power rows.
    pub galois_power_rows: u32,
    /// Double applications that return `r`.
    pub galois_double_rows: u32,
    /// Powers of `s` that were read.
    pub stage2_power_rows: u32,
    /// How many of those powers equal 1.
    pub stage2_one_hits: u32,
    /// Exponent-commutation rows.
    pub stage2_commute_rows: u32,
    /// Stage-2 products enumerated. This census keeps the count at 0.
    pub stage2_products_scanned: u32,
    /// Named stage-2 carrier order.
    pub stage2_carrier: u32,
    /// Power rows at an integer outside the class.
    pub x_outside_rows: u32,
    /// Rows at an exponent above 16.
    pub exponent_outside_rows: u32,
    /// Rows that treat the exponent 2 as Galois.
    pub galois_two_rows: u32,
    /// Whether `2 * 2 = 1 + 8*k` for some integer `k`.
    pub two_square_is_one_plus_eight: bool,
    /// Whether the census quantified over every commutative ring.
    pub every_comm_ring: bool,
    /// Whether the census quantified over every chart.
    pub every_chart: bool,
    /// Whether a rational host was constructed.
    pub rational_host: bool,
    /// Whether `common_readouts` was checked on every word.
    pub common_readouts: bool,
    /// Whether `galois_readouts` was checked on every word.
    pub galois_readouts: bool,
    /// Whether every word was enumerated.
    pub every_word: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Int(i128),
    Var,
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Neg(Box<Term>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Res(u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct S1 {
    a: Res,
    b: Res,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct S2 {
    a: S1,
    b: S1,
}

/// `x` is an integer power and substitution point.
pub fn x_row(x: i128) -> bool {
    (X_MIN..=X_MAX).contains(&x)
}

/// `n` is a power in the class.
pub fn power_row(n: u32) -> bool {
    n <= POWER_MAX
}

/// `k` is a constant substituted for `var`.
pub fn sub_constant_row(k: i128) -> bool {
    (-2..=2).contains(&k)
}

/// `k` is a constant chart in the class.
pub fn chart_constant_row(k: i128) -> bool {
    (CHART_MIN..=CHART_MAX).contains(&k)
}

/// `k` is an exponent in the class.
pub fn exponent_row(k: u32) -> bool {
    k <= EXP_MAX
}

/// `a` is one of the four checked Galois exponents.
pub fn galois_exponent_row(a: u32) -> bool {
    GALOIS.iter().any(|(exp, _)| *exp == a)
}

fn tick(slot: &mut u32) -> Option<()> {
    *slot = slot.checked_add(1)?;
    Some(())
}

fn eight_divides(k: u32) -> Option<bool> {
    let q = k / 8;
    Some(q.checked_mul(8)? == k)
}

fn pow_i128(x: i128, n: u32) -> Option<i128> {
    let mut acc = 1i128;
    for _ in 0..n {
        acc = acc.checked_mul(x)?;
    }
    Some(acc)
}

fn power(n: u32) -> Term {
    match n {
        0 => Term::Int(1),
        n => Term::Mul(Box::new(power(n - 1)), Box::new(Term::Var)),
    }
}

fn real_generator() -> Term {
    Term::Add(Box::new(Term::Var), Box::new(power(7)))
}

fn sub(p: &Term, q: &Term) -> Term {
    match q {
        Term::Int(k) => Term::Int(*k),
        Term::Var => p.clone(),
        Term::Add(a, b) => Term::Add(Box::new(sub(p, a)), Box::new(sub(p, b))),
        Term::Mul(a, b) => Term::Mul(Box::new(sub(p, a)), Box::new(sub(p, b))),
        Term::Neg(a) => Term::Neg(Box::new(sub(p, a))),
    }
}

fn eval_int(x: i128, term: &Term) -> Option<i128> {
    match term {
        Term::Int(k) => Some(*k),
        Term::Var => Some(x),
        Term::Add(a, b) => eval_int(x, a)?.checked_add(eval_int(x, b)?),
        Term::Mul(a, b) => eval_int(x, a)?.checked_mul(eval_int(x, b)?),
        Term::Neg(a) => eval_int(x, a)?.checked_neg(),
    }
}

fn res(raw: u8) -> Option<Res> {
    if raw < MODULUS {
        Some(Res(raw))
    } else {
        None
    }
}

fn reduce(n: u8) -> Option<Res> {
    let v = if n < 5 {
        n
    } else if n < 10 {
        n.checked_sub(5)?
    } else if n < 15 {
        n.checked_sub(10)?
    } else if n < 20 {
        n.checked_sub(15)?
    } else {
        return None;
    };
    res(v)
}

fn add(x: Res, y: Res) -> Option<Res> {
    reduce(x.0.checked_add(y.0)?)
}

fn mul(x: Res, y: Res) -> Option<Res> {
    reduce(x.0.checked_mul(y.0)?)
}

fn neg(x: Res) -> Option<Res> {
    if x.0 == 0 {
        Some(Res(0))
    } else {
        res(5u8.checked_sub(x.0)?)
    }
}

/// Cast a nonnegative integer into the five residues by subtracting 5.
fn cast_mod5(mut k: i128) -> Option<Res> {
    if k < 0 {
        return None;
    }
    while k >= 5 {
        k = k.checked_sub(5)?;
    }
    res(u8::try_from(k).ok()?)
}

fn zero_s1() -> S1 {
    S1 {
        a: Res(0),
        b: Res(0),
    }
}

fn one_s1() -> S1 {
    S1 {
        a: Res(1),
        b: Res(0),
    }
}

fn embed0(x: Res) -> S1 {
    S1 { a: x, b: Res(0) }
}

fn root_s1() -> S1 {
    S1 {
        a: Res(0),
        b: Res(1),
    }
}

fn add_s1(x: S1, y: S1) -> Option<S1> {
    Some(S1 {
        a: add(x.a, y.a)?,
        b: add(x.b, y.b)?,
    })
}

fn neg_s1(x: S1) -> Option<S1> {
    Some(S1 {
        a: neg(x.a)?,
        b: neg(x.b)?,
    })
}

/// DER-16216 stage-1 product. The parameter is the residue 2.
fn mul_s1(x: S1, y: S1) -> Option<S1> {
    let u = res(2)?;
    let ac = mul(x.a, y.a)?;
    let bd = mul(x.b, y.b)?;
    let ubd = mul(u, bd)?;
    let ad = mul(x.a, y.b)?;
    let bc = mul(x.b, y.a)?;
    Some(S1 {
        a: add(ac, ubd)?,
        b: add(ad, bc)?,
    })
}

fn zero_s2() -> S2 {
    S2 {
        a: zero_s1(),
        b: zero_s1(),
    }
}

fn one_s2() -> S2 {
    S2 {
        a: one_s1(),
        b: zero_s1(),
    }
}

fn root_s2() -> S2 {
    S2 {
        a: zero_s1(),
        b: one_s1(),
    }
}

/// Stage-2 product. The parameter is `r`, not a scanned table.
fn mul_s2(x: S2, y: S2) -> Option<S2> {
    let u = root_s1();
    let ac = mul_s1(x.a, y.a)?;
    let bd = mul_s1(x.b, y.b)?;
    let ubd = mul_s1(u, bd)?;
    let ad = mul_s1(x.a, y.b)?;
    let bc = mul_s1(x.b, y.a)?;
    Some(S2 {
        a: add_s1(ac, ubd)?,
        b: add_s1(ad, bc)?,
    })
}

fn one_plus_eight(k: u32) -> Option<u32> {
    1u32.checked_add(8u32.checked_mul(k)?)
}

fn check_integers(census: &mut Census) -> Option<()> {
    let generator = real_generator();
    for x in X_MIN..=X_MAX {
        if !x_row(x) {
            return None;
        }
        for n in 0..=POWER_MAX {
            if !power_row(n) {
                return None;
            }
            let value = eval_int(x, &power(n))?;
            if value != pow_i128(x, n)? {
                return None;
            }
            tick(&mut census.power_rows)?;
        }
        for k in -2..=2 {
            if !sub_constant_row(k) {
                return None;
            }
            check_sub_target(census, x, &Term::Int(k), &generator)?;
        }
        check_sub_target(census, x, &Term::Var, &generator)?;
    }
    if x_row(4) || x_row(-4) || sub_constant_row(3) || sub_constant_row(-3) {
        return None;
    }
    let at_one = eval_int(1, &generator)?;
    let square = at_one.checked_mul(at_one)?;
    let sum = 1i128.checked_add(pow_i128(1, 7)?)?;
    let by_powers = sum.checked_mul(sum)?;
    if at_one != sum || square != ONE_SQUARE || square != by_powers || square == 2 {
        return None;
    }
    census.one_square = square;
    census.one_square_is_two = false;
    Some(())
}

fn check_sub_target(census: &mut Census, x: i128, p: &Term, generator: &Term) -> Option<()> {
    for n in 0..=POWER_MAX {
        check_sub_one(census, x, p, &power(n))?;
    }
    check_sub_one(census, x, p, generator)?;
    Some(())
}

fn check_sub_one(census: &mut Census, x: i128, p: &Term, q: &Term) -> Option<()> {
    let left = eval_int(x, &sub(p, q))?;
    let at = eval_int(x, p)?;
    let right = eval_int(at, q)?;
    if left != right {
        return None;
    }
    tick(&mut census.sub_rows)?;
    Some(())
}

fn check_charts(census: &mut Census) -> Option<()> {
    let mut values = [0i128; CHART_COUNT as usize];
    for (index, k) in (CHART_MIN..=CHART_MAX).enumerate() {
        if !chart_constant_row(k) {
            return None;
        }
        let value = eval_int(CHART_POINT, &Term::Int(k))?;
        if value != k {
            return None;
        }
        values[index] = value;
        tick(&mut census.chart_values)?;
    }
    if chart_constant_row(9) || chart_constant_row(-9) {
        return None;
    }
    for i in 0..values.len() {
        for j in (i + 1)..values.len() {
            if values[i] == values[j] {
                return None;
            }
            tick(&mut census.chart_pairs)?;
        }
    }
    let zero = eval_int(CHART_POINT, &Term::Int(0))?;
    let five = eval_int(CHART_POINT, &Term::Int(5))?;
    if zero == five {
        return None;
    }
    census.chart_zero_ne_five = true;
    let mod_zero = cast_mod5(0)?;
    let mod_five = cast_mod5(5)?;
    if mod_zero != mod_five || mod_zero != Res(0) {
        return None;
    }
    census.mod5_zero_eq_five = true;
    census.mod5_injective = false;
    Some(())
}

fn check_root(census: &mut Census) -> Option<()> {
    let r = root_s1();
    let one = one_s1();
    let minus_one = neg_s1(one)?;
    if minus_one != embed0(res(4)?) {
        return None;
    }
    let mut powers = [one; EXP_COUNT as usize];
    let mut acc = one;
    for k in 0..=EXP_MAX {
        if !exponent_row(k) {
            return None;
        }
        powers[usize::try_from(k).ok()?] = acc;
        let divides = eight_divides(k)?;
        if (acc == one) != divides {
            return None;
        }
        if acc == one {
            tick(&mut census.r_one_hits)?;
        }
        if k == 4 {
            if acc != minus_one {
                return None;
            }
            census.r_fourth_is_minus_one = true;
        }
        tick(&mut census.r_power_rows)?;
        if k < EXP_MAX {
            acc = mul_s1(acc, r)?;
        }
    }
    let two = add_s1(one, one)?;
    if two != embed0(res(2)?) || two == zero_s1() {
        return None;
    }
    let sum = add_s1(powers[1], powers[7])?;
    if mul_s1(sum, sum)? != two {
        return None;
    }
    census.sqrt_two_is_ring_two = true;
    census.ring_two_nonzero = true;
    check_residues(census)?;
    check_galois(census, r, &powers)?;
    check_stage2(census)?;
    Some(())
}

fn check_residues(census: &mut Census) -> Option<()> {
    let one = res(1)?;
    for raw in 0..MODULUS {
        let x = res(raw)?;
        let mut acc = one;
        let mut pattern = true;
        for k in 0..=EXP_MAX {
            if (acc == one) != eight_divides(k)? {
                pattern = false;
            }
            tick(&mut census.residue_power_rows)?;
            if k < EXP_MAX {
                acc = mul(acc, x)?;
            }
        }
        if pattern {
            tick(&mut census.residue_eighth_roots)?;
        }
    }
    if census.residue_eighth_roots != 0 {
        return None;
    }
    Some(())
}

fn check_galois(census: &mut Census, r: S1, powers: &[S1]) -> Option<()> {
    let one = one_s1();
    if galois_exponent_row(2) || exponent_row(17) {
        return None;
    }
    census.exponent_outside_rows = 0;
    census.x_outside_rows = 0;
    census.galois_two_rows = 0;
    let two_square = 2u32.checked_mul(2)?;
    census.two_square_is_one_plus_eight = one_plus_eight(0)? == two_square
        || one_plus_eight(1)? == two_square;
    if census.two_square_is_one_plus_eight {
        return None;
    }
    for (a, k) in GALOIS {
        if !galois_exponent_row(a) {
            return None;
        }
        let aa = a.checked_mul(a)?;
        if aa != one_plus_eight(k)? {
            return None;
        }
        let base = powers[usize::try_from(a).ok()?];
        let mut acc = one;
        for exp in 0..=EXP_MAX {
            if (acc == one) != eight_divides(exp)? {
                return None;
            }
            tick(&mut census.galois_power_rows)?;
            if exp < EXP_MAX {
                acc = mul_s1(acc, base)?;
            }
        }
        let mut twice = one;
        for _ in 0..a {
            twice = mul_s1(twice, base)?;
        }
        if twice != r {
            return None;
        }
        tick(&mut census.galois_double_rows)?;
    }
    Some(())
}

fn check_stage2(census: &mut Census) -> Option<()> {
    let carrier = STAGE1.checked_mul(STAGE1)?;
    if carrier != STAGE2 {
        return None;
    }
    census.stage2_carrier = carrier;
    census.stage2_products_scanned = 0;
    let s = root_s2();
    let one = one_s2();
    if s == one || s == zero_s2() {
        return None;
    }
    let mut acc = one;
    for k in 0..=EXP_MAX {
        let at_end = k == 0 || k == EXP_MAX;
        if (acc == one) != at_end {
            return None;
        }
        if acc == one {
            tick(&mut census.stage2_one_hits)?;
        }
        tick(&mut census.stage2_power_rows)?;
        if k < EXP_MAX {
            acc = mul_s2(acc, s)?;
        }
    }
    for (a, _) in GALOIS {
        let sa = pow_s2(s, a)?;
        let left = mul_s2(sa, sa)?;
        let squared = mul_s2(s, s)?;
        let right = pow_s2(squared, a)?;
        if left != right {
            return None;
        }
        tick(&mut census.stage2_commute_rows)?;
    }
    if census.stage2_products_scanned != 0 {
        return None;
    }
    Some(())
}

fn pow_s2(base: S2, n: u32) -> Option<S2> {
    let mut acc = one_s2();
    for _ in 0..n {
        acc = mul_s2(acc, base)?;
    }
    Some(acc)
}

fn counts_match(census: &Census) -> Option<()> {
    let power_rows = X_COUNT.checked_mul(POWER_COUNT)?;
    let sub_rows = X_COUNT
        .checked_mul(SUB_TERM_COUNT)?
        .checked_mul(SUB_TARGET_COUNT)?;
    let chart_span = u32::try_from(CHART_MAX.checked_sub(CHART_MIN)?).ok()?;
    let chart_count = chart_span.checked_add(1)?;
    let chart_pairs = chart_count.checked_mul(chart_count.checked_sub(1)?)? / 2;
    let residue_rows = u32::from(MODULUS).checked_mul(EXP_COUNT)?;
    let galois_rows = GALOIS_COUNT.checked_mul(EXP_COUNT)?;
    if power_rows != POWER_ROWS
        || sub_rows != SUB_ROWS
        || chart_count != CHART_COUNT
        || chart_pairs != CHART_PAIRS
        || residue_rows != RESIDUE_POWER_ROWS
        || galois_rows != GALOIS_POWER_ROWS
        || census.power_rows != POWER_ROWS
        || census.sub_rows != SUB_ROWS
        || census.one_square != ONE_SQUARE
        || census.one_square_is_two
        || census.chart_values != CHART_COUNT
        || census.chart_pairs != CHART_PAIRS
        || !census.chart_zero_ne_five
        || !census.mod5_zero_eq_five
        || census.mod5_injective
        || census.r_power_rows != R_POWER_ROWS
        || census.r_one_hits != ORDER8_HITS
        || !census.r_fourth_is_minus_one
        || !census.sqrt_two_is_ring_two
        || !census.ring_two_nonzero
        || census.residue_power_rows != RESIDUE_POWER_ROWS
        || census.residue_eighth_roots != 0
        || census.galois_power_rows != GALOIS_POWER_ROWS
        || census.galois_double_rows != GALOIS_DOUBLE_ROWS
        || census.stage2_power_rows != STAGE2_POWER_ROWS
        || census.stage2_one_hits != STAGE2_ONE_HITS
        || census.stage2_commute_rows != STAGE2_COMMUTE_ROWS
        || census.stage2_products_scanned != 0
        || census.stage2_carrier != STAGE2
        || census.x_outside_rows != 0
        || census.exponent_outside_rows != 0
        || census.galois_two_rows != 0
        || census.two_square_is_one_plus_eight
        || census.every_comm_ring
        || census.every_chart
        || census.rational_host
        || census.common_readouts
        || census.galois_readouts
        || census.every_word
    {
        return None;
    }
    Some(())
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn cyclotomic_charts_census() -> Option<Census> {
    let mut census = Census {
        power_rows: 0,
        sub_rows: 0,
        one_square: 0,
        one_square_is_two: true,
        chart_values: 0,
        chart_pairs: 0,
        chart_zero_ne_five: false,
        mod5_zero_eq_five: false,
        mod5_injective: true,
        r_power_rows: 0,
        r_one_hits: 0,
        r_fourth_is_minus_one: false,
        sqrt_two_is_ring_two: false,
        ring_two_nonzero: false,
        residue_power_rows: 0,
        residue_eighth_roots: 0,
        galois_power_rows: 0,
        galois_double_rows: 0,
        stage2_power_rows: 0,
        stage2_one_hits: 0,
        stage2_commute_rows: 0,
        stage2_products_scanned: 1,
        stage2_carrier: 0,
        x_outside_rows: 1,
        exponent_outside_rows: 1,
        galois_two_rows: 1,
        two_square_is_one_plus_eight: true,
        every_comm_ring: true,
        every_chart: true,
        rational_host: true,
        common_readouts: true,
        galois_readouts: true,
        every_word: true,
    };
    check_integers(&mut census)?;
    check_charts(&mut census)?;
    check_root(&mut census)?;
    census.every_comm_ring = false;
    census.every_chart = false;
    census.rational_host = false;
    census.common_readouts = false;
    census.galois_readouts = false;
    census.every_word = false;
    counts_match(&census)?;
    if ONE_SQUARE_ROWS != 1 || MOD5_AGREEMENTS != 1 {
        return None;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cyclotomic_charts_census_counts() {
        let census = cyclotomic_charts_census().expect("census identities hold");
        assert_eq!(census.power_rows, POWER_ROWS);
        assert_eq!(census.sub_rows, SUB_ROWS);
        assert_eq!(census.one_square, ONE_SQUARE);
        assert!(!census.one_square_is_two);
        assert_eq!(census.chart_values, CHART_COUNT);
        assert_eq!(census.chart_pairs, CHART_PAIRS);
        assert!(census.chart_zero_ne_five);
        assert!(census.mod5_zero_eq_five);
        assert!(!census.mod5_injective);
        assert_eq!(census.r_power_rows, R_POWER_ROWS);
        assert_eq!(census.r_one_hits, ORDER8_HITS);
        assert!(census.r_fourth_is_minus_one);
        assert!(census.sqrt_two_is_ring_two);
        assert!(census.ring_two_nonzero);
        assert_eq!(census.residue_power_rows, RESIDUE_POWER_ROWS);
        assert_eq!(census.residue_eighth_roots, 0);
        assert_eq!(census.galois_power_rows, GALOIS_POWER_ROWS);
        assert_eq!(census.galois_double_rows, GALOIS_DOUBLE_ROWS);
        assert_eq!(census.stage2_power_rows, STAGE2_POWER_ROWS);
        assert_eq!(census.stage2_one_hits, STAGE2_ONE_HITS);
        assert_eq!(census.stage2_commute_rows, STAGE2_COMMUTE_ROWS);
        assert_eq!(census.stage2_products_scanned, 0);
        assert_eq!(census.stage2_carrier, STAGE2);
        assert!(!census.every_comm_ring);
        assert!(!census.every_chart);
        assert!(!census.rational_host);
        assert!(!census.common_readouts);
        assert!(!census.galois_readouts);
        assert!(!census.every_word);
    }

    /// An outside integer, the exponent 2, and a stage-2 product scan are not rows.
    #[test]
    fn cyclotomic_charts_outside_rows_are_not_counted() {
        assert!(x_row(-3));
        assert!(x_row(3));
        assert!(!x_row(4));
        assert!(!x_row(-4));
        assert!(power_row(0));
        assert!(power_row(8));
        assert!(!power_row(9));
        assert!(sub_constant_row(-2));
        assert!(sub_constant_row(2));
        assert!(!sub_constant_row(3));
        assert!(chart_constant_row(-8));
        assert!(chart_constant_row(8));
        assert!(!chart_constant_row(9));
        assert!(exponent_row(0));
        assert!(exponent_row(16));
        assert!(!exponent_row(17));
        assert!(galois_exponent_row(1));
        assert!(galois_exponent_row(7));
        assert!(!galois_exponent_row(2));
        assert!(!galois_exponent_row(4));
        assert!(!galois_exponent_row(9));

        let census = cyclotomic_charts_census().expect("census identities hold");
        assert_eq!(census.x_outside_rows, 0);
        assert_eq!(census.exponent_outside_rows, 0);
        assert_eq!(census.galois_two_rows, 0);
        assert!(!census.two_square_is_one_plus_eight);
        assert_eq!(census.stage2_products_scanned, 0);
        assert!(!census.one_square_is_two);
        assert!(!census.mod5_injective);
        assert!(!census.rational_host);
        assert!(!census.every_word);
    }
}
