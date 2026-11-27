//! DER-16216 (`DYADICTOWER`).
//!
//! Finite census of `lean4/FiniteToContinuum/DyadicTower.lean`.
//! `DyadicCharacterStabilization.lean` is unchanged, and so is the tower
//! file. The direct limit, `Tail`, the quotient, `NoZeroDivisors` of
//! the limit, `domain_step` and `anis_step` past the checked stage, and
//! `PrimitiveRoot` at every `n` stay in Lean. This census does not
//! claim every level. Residues are exact integers modulo 5. No floating
//! value is formed. Overflow is a failed check, not a wrapped success.
//!
//! Task: check the domain law on the five residues, anisotropy of the
//! parameter 2, that `2 * 2 = 4 = -1`, and that 2 and 1 are nonzero.
//! On the 25-element stage, check that embed preserves 0, 1, addition,
//! negation, and multiplication and is injective, that the root squares
//! to embed of 2, that the norm is multiplicative, that the stage is a
//! domain, that the new root is anisotropic, and that addition and
//! multiplication are associative and commutative with both
//! distributive laws. On the 625-element stage, check the cardinality,
//! that embed of each of the 25 predecessors preserves 0 and 1 and is
//! injective, and that its root squares to the embed of the stage-1
//! parameter. For zeta `n` with `n` from 0 through 4, check orders
//! 1, 2, 4, 8, 16, that a positive power through that order equals one
//! only at the order, and that zeta `(n + 1)` squared equals zeta `n`
//! for `n` from 0 through 3. In the five-element field that square is
//! equality of residues. At the next two steps it is equality with the
//! embed of the lower value, the stage form of `root_sq`. The limit
//! map `inc` is not evaluated.
//! Comparison class: residues modulo 5. Stage 0 is all 5 residues.
//! Stage 1 is all 25 pairs. Stage 2 is the 625 pairs of those pairs
//! and is not a product table. Zeta levels are 0 through 4 only.
//! A sixth residue is not a row. A stage-2 product is not a row.
//! A stage-3 element is not a row. The direct limit is not a row.
//! Cost measure: 25 stage-0 products and 25 anisotropy pairs; 5
//! negations and 25 embed pairs on those residues; 625 stage-1
//! products, 625 norm pairs, and 625 anisotropy pairs; 15625 stage-1
//! triples; 25 stage-1 elements and 625 embed comparisons; 31 positive
//! zeta powers. The carrier orders are 5, 25, and 625. They square.
//! They do not double. The order that doubles is the primitive-root
//! order.
//!
//! `Quad` multiplication is `(a, b) * (c, d) = (a*c + u*b*d, a*d + b*c)`,
//! `embed x = (x, 0)`, `root = (0, 1)`, and `norm (a, b) = a*a - u*b*b`.
//! Parameter `u` at stage 1 is 2. The stage-1 parameter is that root.
//! Zeta 0 is the residue 1. Zeta 1 is 4. Zeta 2 is 2. Zeta 3 is the
//! stage-1 root `(0, 1)`. Zeta 4 is the stage-2 root.

/// Modulus of the five-element field.
pub const MODULUS: u8 = 5;

/// Stage-0 carrier order.
pub const STAGE0: u32 = 5;

/// Products checked for the stage-0 domain law.
pub const STAGE0_PRODUCTS: u32 = 25;

/// Pairs checked for anisotropy of the parameter 2.
pub const STAGE0_ANIS_PAIRS: u32 = 25;

/// Negations checked while embed leaves the five residues.
pub const EMBED0_NEGS: u32 = 5;

/// Pairs checked for embed of addition, multiplication, and injectivity.
pub const EMBED0_PAIRS: u32 = 25;

/// Stage-1 carrier order.
pub const STAGE1: u32 = 25;

/// Products checked for the stage-1 domain law. Also the norm pairs.
pub const STAGE1_PRODUCTS: u32 = 625;

/// Pairs checked for anisotropy of the stage-1 root.
pub const STAGE1_ANIS_PAIRS: u32 = 625;

/// Triples checked for the stage-1 ring laws.
pub const STAGE1_TRIPLES: u32 = 15_625;

/// Stage-2 carrier order. `25 * 25`.
pub const STAGE2: u32 = 625;

/// Stage-1 elements whose embed into stage 2 is checked.
pub const EMBED1_ELEMENTS: u32 = 25;

/// Ordered embed comparisons on the stage-1 carrier.
pub const EMBED1_PAIRS: u32 = 625;

/// Stage-3 carrier order. Computed, not allocated. `625 * 625`.
pub const STAGE3_CARRIER: u32 = 390_625;

/// Zeta levels checked: `0` through `4`.
pub const ZETA_LEVELS: u32 = 5;

/// Positive powers checked: `1 + 2 + 4 + 8 + 16`.
pub const ZETA_POWERS: u32 = 31;

/// Square relations checked: `n` from 0 through 3.
pub const SQUARE_STEPS: u32 = 4;

/// Primitive-root orders at zeta `0` through `4`.
pub const ORDERS: [u32; 5] = [1, 2, 4, 8, 16];

/// The next double. Not a checked zeta level.
pub const NEXT_ORDER_UNCHECKED: u32 = 32;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub stage0: u32,
    pub stage0_products: u32,
    pub stage0_anis_pairs: u32,
    pub embed0_negs: u32,
    pub embed0_pairs: u32,
    pub stage1: u32,
    pub stage1_products: u32,
    pub stage1_norm_pairs: u32,
    pub stage1_anis_pairs: u32,
    pub stage1_triples: u32,
    pub stage2: u32,
    pub embed1_elements: u32,
    pub embed1_pairs: u32,
    pub stage2_products_scanned: u32,
    pub stage3_elements: u32,
    pub stage3_carrier: u32,
    pub zeta_levels: u32,
    pub zeta_powers: u32,
    pub square_steps: u32,
    pub orders: [u32; 5],
    pub next_order_unchecked: u32,
    pub parameter_one_not_anisotropic: bool,
    pub four_ne_one: bool,
    pub carrier_squares: bool,
    pub carrier_does_not_double: bool,
    pub orders_double: bool,
    pub zeta3_is_root: bool,
    pub zeta4_is_root: bool,
    pub limit_claimed: bool,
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

fn res(raw: u8) -> Option<Res> {
    if raw < MODULUS {
        Some(Res(raw))
    } else {
        None
    }
}

/// `true` when `raw` is one of the five residues.
pub fn residue_in_census(raw: u8) -> bool {
    res(raw).is_some()
}

fn tick(slot: &mut u32) -> Option<()> {
    *slot = slot.checked_add(1)?;
    Some(())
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

fn root0() -> S1 {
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

fn norm_s1(x: S1) -> Option<Res> {
    let u = res(2)?;
    let aa = mul(x.a, x.a)?;
    let bb = mul(x.b, x.b)?;
    let ubb = mul(u, bb)?;
    add(aa, neg(ubb)?)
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

fn embed1(x: S1) -> S2 {
    S2 {
        a: x,
        b: zero_s1(),
    }
}

fn root1() -> S2 {
    S2 {
        a: zero_s1(),
        b: one_s1(),
    }
}

fn mul_s2(x: S2, y: S2) -> Option<S2> {
    let u = root0();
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

/// `1 * 1 = 1 * (1 * 1)`, and the witness is not zero.
pub fn parameter_one_is_not_anisotropic() -> Option<bool> {
    let one = res(1)?;
    let lhs = mul(one, one)?;
    let rhs = mul(one, mul(one, one)?)?;
    Some(lhs == rhs && one != Res(0))
}

/// `2 * 2 = 4`, `4 + 1 = 0`, and `4` is not `1`.
pub fn four_is_not_one() -> Option<bool> {
    let four = mul(res(2)?, res(2)?)?;
    Some(four == res(4)? && add(four, res(1)?)? == Res(0) && four != res(1)?)
}

fn stage0(census: &mut Census) -> Option<()> {
    let mut residues = [Res(0); 5];
    for raw in 0u8..5 {
        residues[usize::from(raw)] = res(raw)?;
        tick(&mut census.stage0)?;
    }
    if census.stage0 != STAGE0 {
        return None;
    }
    let zero = res(0)?;
    let one = res(1)?;
    let two = res(2)?;
    if one == zero || two == zero {
        return None;
    }
    for &x in &residues {
        for &y in &residues {
            let prod = mul(x, y)?;
            if prod == zero && x != zero && y != zero {
                return None;
            }
            tick(&mut census.stage0_products)?;
            let lhs = mul(x, x)?;
            let rhs = mul(two, mul(y, y)?)?;
            if lhs == rhs && (x != zero || y != zero) {
                return None;
            }
            tick(&mut census.stage0_anis_pairs)?;
        }
    }
    if parameter_one_is_not_anisotropic()? != true {
        return None;
    }
    census.parameter_one_not_anisotropic = true;
    if four_is_not_one()? != true {
        return None;
    }
    census.four_ne_one = true;
    Some(())
}

fn embed_from_stage0(census: &mut Census) -> Option<()> {
    let zero = res(0)?;
    let one = res(1)?;
    if embed0(zero) != zero_s1() || embed0(one) != one_s1() {
        return None;
    }
    if mul_s1(root0(), root0())? != embed0(res(2)?) {
        return None;
    }
    for raw_x in 0u8..5 {
        let x = res(raw_x)?;
        if neg_s1(embed0(x))? != embed0(neg(x)?) {
            return None;
        }
        tick(&mut census.embed0_negs)?;
        for raw_y in 0u8..5 {
            let y = res(raw_y)?;
            if add_s1(embed0(x), embed0(y))? != embed0(add(x, y)?) {
                return None;
            }
            if mul_s1(embed0(x), embed0(y))? != embed0(mul(x, y)?) {
                return None;
            }
            if (embed0(x) == embed0(y)) != (x == y) {
                return None;
            }
            tick(&mut census.embed0_pairs)?;
        }
    }
    Some(())
}

fn stage1_elements() -> Option<Vec<S1>> {
    let mut elements = Vec::with_capacity(STAGE1 as usize);
    for raw_a in 0u8..5 {
        for raw_b in 0u8..5 {
            elements.push(S1 {
                a: res(raw_a)?,
                b: res(raw_b)?,
            });
        }
    }
    if elements.len() != STAGE1 as usize {
        return None;
    }
    let mut equal = 0u32;
    for x in &elements {
        for y in &elements {
            if x == y {
                equal = equal.checked_add(1)?;
            }
        }
    }
    if equal != STAGE1 {
        return None;
    }
    Some(elements)
}

fn stage1(census: &mut Census, elements: &[S1]) -> Option<()> {
    let zero = zero_s1();
    let root = root0();
    for &x in elements {
        tick(&mut census.stage1)?;
        for &y in elements {
            let prod = mul_s1(x, y)?;
            if prod == zero && x != zero && y != zero {
                return None;
            }
            tick(&mut census.stage1_products)?;
            let nprod = norm_s1(prod)?;
            if nprod != mul(norm_s1(x)?, norm_s1(y)?)? {
                return None;
            }
            tick(&mut census.stage1_norm_pairs)?;
            let xx = mul_s1(x, x)?;
            let yy = mul_s1(y, y)?;
            if xx == mul_s1(root, yy)? && (x != zero || y != zero) {
                return None;
            }
            tick(&mut census.stage1_anis_pairs)?;
        }
    }
    for &x in elements {
        for &y in elements {
            for &z in elements {
                let xy = add_s1(x, y)?;
                let yz = add_s1(y, z)?;
                if add_s1(xy, z)? != add_s1(x, yz)? {
                    return None;
                }
                if xy != add_s1(y, x)? {
                    return None;
                }
                let xy_m = mul_s1(x, y)?;
                let yz_m = mul_s1(y, z)?;
                if mul_s1(xy_m, z)? != mul_s1(x, yz_m)? {
                    return None;
                }
                if xy_m != mul_s1(y, x)? {
                    return None;
                }
                if mul_s1(x, yz)? != add_s1(mul_s1(x, y)?, mul_s1(x, z)?)? {
                    return None;
                }
                if mul_s1(yz, x)? != add_s1(mul_s1(y, x)?, mul_s1(z, x)?)? {
                    return None;
                }
                tick(&mut census.stage1_triples)?;
            }
        }
    }
    Some(())
}

fn stage2(census: &mut Census, elements: &[S1]) -> Option<()> {
    for &x in elements {
        for &y in elements {
            let element = S2 { a: x, b: y };
            if element.a != x || element.b != y {
                return None;
            }
            tick(&mut census.stage2)?;
        }
    }
    let product = (elements.len() as u32).checked_mul(elements.len() as u32)?;
    if census.stage2 != product || census.stage2 != STAGE2 {
        return None;
    }
    if census.stage2_products_scanned != 0 || census.stage3_elements != 0 {
        return None;
    }
    census.stage3_carrier = census.stage2.checked_mul(census.stage2)?;
    if census.stage3_carrier != STAGE3_CARRIER {
        return None;
    }
    if embed1(zero_s1()) != zero_s2() || embed1(one_s1()) != one_s2() {
        return None;
    }
    for &x in elements {
        tick(&mut census.embed1_elements)?;
        for &y in elements {
            if (embed1(x) == embed1(y)) != (x == y) {
                return None;
            }
            tick(&mut census.embed1_pairs)?;
        }
    }
    if mul_s2(root1(), root1())? != embed1(root0()) {
        return None;
    }
    Some(())
}

fn powers_hit_one_only_at(order: u32, mut step: impl FnMut() -> Option<bool>) -> Option<bool> {
    if order == 0 {
        return Some(false);
    }
    let mut hit = false;
    for k in 1..=order {
        let is_one = step()?;
        if is_one && k != order {
            return Some(false);
        }
        if is_one {
            hit = true;
        }
    }
    Some(hit)
}

fn zeta(census: &mut Census) -> Option<()> {
    let z0 = res(1)?;
    let z1 = res(4)?;
    let z2 = res(2)?;
    let z3 = root0();
    let z4 = root1();
    if z3 != (S1 { a: Res(0), b: Res(1) }) || z4 != root1() {
        return None;
    }
    census.zeta3_is_root = z3 == root0();
    census.zeta4_is_root = z4 == root1();
    if !census.zeta3_is_root || !census.zeta4_is_root || z1 == z0 {
        return None;
    }

    let mut acc = z0;
    let hit = powers_hit_one_only_at(ORDERS[0], || {
        acc = mul(acc, z0)?;
        tick(&mut census.zeta_powers)?;
        Some(acc == z0)
    })?;
    if !hit {
        return None;
    }
    tick(&mut census.zeta_levels)?;

    let mut acc = res(1)?;
    let hit = powers_hit_one_only_at(ORDERS[1], || {
        acc = mul(acc, z1)?;
        tick(&mut census.zeta_powers)?;
        Some(acc == res(1)?)
    })?;
    if !hit {
        return None;
    }
    tick(&mut census.zeta_levels)?;

    let mut acc = res(1)?;
    let hit = powers_hit_one_only_at(ORDERS[2], || {
        acc = mul(acc, z2)?;
        tick(&mut census.zeta_powers)?;
        Some(acc == res(1)?)
    })?;
    if !hit {
        return None;
    }
    tick(&mut census.zeta_levels)?;

    let mut acc = one_s1();
    let one = one_s1();
    let hit = powers_hit_one_only_at(ORDERS[3], || {
        acc = mul_s1(acc, z3)?;
        tick(&mut census.zeta_powers)?;
        Some(acc == one)
    })?;
    if !hit {
        return None;
    }
    tick(&mut census.zeta_levels)?;

    let mut acc = one_s2();
    let one = one_s2();
    let hit = powers_hit_one_only_at(ORDERS[4], || {
        acc = mul_s2(acc, z4)?;
        tick(&mut census.zeta_powers)?;
        Some(acc == one)
    })?;
    if !hit {
        return None;
    }
    tick(&mut census.zeta_levels)?;

    if mul(z1, z1)? != z0 {
        return None;
    }
    tick(&mut census.square_steps)?;
    if mul(z2, z2)? != z1 {
        return None;
    }
    tick(&mut census.square_steps)?;
    if mul_s1(z3, z3)? != embed0(z2) {
        return None;
    }
    tick(&mut census.square_steps)?;
    if mul_s2(z4, z4)? != embed1(z3) {
        return None;
    }
    tick(&mut census.square_steps)?;
    census.orders = ORDERS;
    Some(())
}

fn orders_and_carriers(census: &mut Census) -> Option<()> {
    let mut expected = 1u32;
    for order in ORDERS {
        if order != expected {
            return None;
        }
        expected = expected.checked_mul(2)?;
    }
    if expected != NEXT_ORDER_UNCHECKED {
        return None;
    }
    census.next_order_unchecked = expected;
    census.orders_double = true;
    let c0 = STAGE0;
    let c1 = c0.checked_mul(c0)?;
    let c2 = c1.checked_mul(c1)?;
    if c1 != STAGE1 || c2 != STAGE2 {
        return None;
    }
    if c1 == c0.checked_mul(2)? || c2 == c1.checked_mul(2)? {
        return None;
    }
    census.carrier_squares = true;
    census.carrier_does_not_double = true;
    Some(())
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn dyadic_tower_census() -> Option<Census> {
    let mut census = Census {
        stage0: 0,
        stage0_products: 0,
        stage0_anis_pairs: 0,
        embed0_negs: 0,
        embed0_pairs: 0,
        stage1: 0,
        stage1_products: 0,
        stage1_norm_pairs: 0,
        stage1_anis_pairs: 0,
        stage1_triples: 0,
        stage2: 0,
        embed1_elements: 0,
        embed1_pairs: 0,
        stage2_products_scanned: 0,
        stage3_elements: 0,
        stage3_carrier: 0,
        zeta_levels: 0,
        zeta_powers: 0,
        square_steps: 0,
        orders: [0; 5],
        next_order_unchecked: 0,
        parameter_one_not_anisotropic: false,
        four_ne_one: false,
        carrier_squares: false,
        carrier_does_not_double: false,
        orders_double: false,
        zeta3_is_root: false,
        zeta4_is_root: false,
        limit_claimed: false,
    };
    stage0(&mut census)?;
    embed_from_stage0(&mut census)?;
    let elements = stage1_elements()?;
    stage1(&mut census, &elements)?;
    stage2(&mut census, &elements)?;
    zeta(&mut census)?;
    orders_and_carriers(&mut census)?;
    if census.limit_claimed
        || census.stage2_products_scanned != 0
        || census.stage3_elements != 0
    {
        return None;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn closed(left: u32, right: u32) -> u32 {
        left.checked_mul(right).expect("closed form fits")
    }

    #[test]
    fn dyadic_tower_census_counts() {
        assert_eq!(closed(STAGE0, STAGE0), STAGE0_PRODUCTS);
        assert_eq!(STAGE0_PRODUCTS, STAGE0_ANIS_PAIRS);
        assert_eq!(closed(STAGE0, STAGE0), EMBED0_PAIRS);
        assert_eq!(closed(STAGE1, STAGE1), STAGE1_PRODUCTS);
        assert_eq!(STAGE1_PRODUCTS, STAGE1_ANIS_PAIRS);
        assert_eq!(closed(STAGE1_PRODUCTS, STAGE1), STAGE1_TRIPLES);
        assert_eq!(closed(STAGE1, STAGE1), STAGE2);
        assert_eq!(closed(STAGE2, STAGE2), STAGE3_CARRIER);
        assert_eq!(closed(EMBED1_ELEMENTS, EMBED1_ELEMENTS), EMBED1_PAIRS);
        let powers = ORDERS.iter().try_fold(0u32, |acc, order| acc.checked_add(*order));
        assert_eq!(powers, Some(ZETA_POWERS));
        assert_eq!(ORDERS.len(), ZETA_LEVELS as usize);

        let census = dyadic_tower_census().expect("census identities hold");
        assert_eq!(census.stage0, STAGE0);
        assert_eq!(census.stage0_products, STAGE0_PRODUCTS);
        assert_eq!(census.stage0_anis_pairs, STAGE0_ANIS_PAIRS);
        assert_eq!(census.embed0_negs, EMBED0_NEGS);
        assert_eq!(census.embed0_pairs, EMBED0_PAIRS);
        assert_eq!(census.stage1, STAGE1);
        assert_eq!(census.stage1_products, STAGE1_PRODUCTS);
        assert_eq!(census.stage1_norm_pairs, STAGE1_PRODUCTS);
        assert_eq!(census.stage1_anis_pairs, STAGE1_ANIS_PAIRS);
        assert_eq!(census.stage1_triples, STAGE1_TRIPLES);
        assert_eq!(census.stage2, STAGE2);
        assert_eq!(census.embed1_elements, EMBED1_ELEMENTS);
        assert_eq!(census.embed1_pairs, EMBED1_PAIRS);
        assert_eq!(census.stage2_products_scanned, 0);
        assert_eq!(census.stage3_elements, 0);
        assert_eq!(census.stage3_carrier, STAGE3_CARRIER);
        assert_eq!(census.zeta_levels, ZETA_LEVELS);
        assert_eq!(census.zeta_powers, ZETA_POWERS);
        assert_eq!(census.square_steps, SQUARE_STEPS);
        assert_eq!(census.orders, ORDERS);
        assert_eq!(census.next_order_unchecked, NEXT_ORDER_UNCHECKED);
        assert!(census.parameter_one_not_anisotropic);
        assert!(census.four_ne_one);
        assert!(census.carrier_squares);
        assert!(census.carrier_does_not_double);
        assert!(census.orders_double);
        assert!(census.zeta3_is_root);
        assert!(census.zeta4_is_root);
        assert!(!census.limit_claimed);
        assert_eq!(parameter_one_is_not_anisotropic(), Some(true));
        assert_eq!(four_is_not_one(), Some(true));
        assert_ne!(STAGE2, STAGE1.checked_mul(2).expect("double fits"));
        assert_ne!(STAGE1, STAGE0.checked_mul(2).expect("double fits"));
    }

    /// A sixth residue, a stage-2 product table, and a stage-3 element are not rows.
    #[test]
    fn dyadic_tower_outside_rows_are_not_counted() {
        assert!(residue_in_census(0));
        assert!(residue_in_census(4));
        assert!(!residue_in_census(5));
        assert!(!residue_in_census(255));
        assert_eq!(parameter_one_is_not_anisotropic(), Some(true));
        assert_eq!(four_is_not_one(), Some(true));
        let census = dyadic_tower_census().expect("census identities hold");
        assert_eq!(census.stage2_products_scanned, 0);
        assert_eq!(census.stage3_elements, 0);
        assert_eq!(census.stage3_carrier, STAGE3_CARRIER);
        assert_ne!(census.orders[1], census.orders[0]);
        assert_eq!(census.next_order_unchecked, 32);
        assert!(!census.limit_claimed);
    }
}
