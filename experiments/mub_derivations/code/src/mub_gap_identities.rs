// SPDX-License-Identifier: Apache-2.0
//! Exact identities used by `MUB.ConditionalGap`.
//! Comparisons are computed coefficient-wise. No floats and no search.

use std::collections::BTreeMap;

fn mismatch(what: &str, left: impl std::fmt::Display, right: impl std::fmt::Display) -> String {
    format!("{what}: {left} vs {right}")
}

fn same_i128(what: &str, left: i128, right: i128) -> Result<(), String> {
    if left == right {
        Ok(())
    } else {
        Err(mismatch(what, left, right))
    }
}

fn pow10_small(k: u32) -> Result<i128, String> {
    let mut p = 1i128;
    for _ in 0..k {
        p = p
            .checked_mul(10)
            .ok_or_else(|| format!("10^{k} does not fit i128"))?;
    }
    Ok(p)
}

fn paper_parts() -> Result<(i128, i128, i128), String> {
    let thirteen_sq = 13i128.checked_mul(13).ok_or("13^2")?;
    let twelve_sq = 12i128.checked_mul(12).ok_or("12^2")?;
    let pair = thirteen_sq.checked_add(twelve_sq).ok_or("13^2+12^2")?;
    let gram_main = 72i128.checked_mul(pair).ok_or("72*(13^2+12^2)")?;
    let gram = gram_main.checked_add(thirteen_sq).ok_or("gram paper")?;
    let inner = 6i128
        .checked_mul(2)
        .and_then(|v| v.checked_mul(twelve_sq))
        .and_then(|v| v.checked_add(1))
        .ok_or("loose factor")?;
    let inner_sq = inner.checked_mul(inner).ok_or("loose square")?;
    let overlaps = 126i128.checked_mul(inner_sq).ok_or("126*looseSq")?;
    let total = gram.checked_add(overlaps).ok_or("paper total")?;
    Ok((gram, inner_sq, total))
}

fn check_paper_integer() -> Result<(), String> {
    let (gram, _, total) = paper_parts()?;
    same_i128("paper coefficient sum", total, 376_692_271)?;
    let billion = pow10_small(9)?;
    if total >= billion {
        return Err(mismatch("paper sum < 10^9", total, billion));
    }
    let thirteen_sq = 13i128 * 13;
    let twelve_sq = 12i128 * 12;
    let structural = 2 * (6 * thirteen_sq + 30 * (2 * twelve_sq)) + thirteen_sq;
    if structural > gram {
        return Err(mismatch("structural gram <= paper gram", structural, gram));
    }
    Ok(())
}

#[derive(Clone)]
enum E {
    C(i32),
    V(u16),
    A(Box<E>, Box<E>),
    M(Box<E>, Box<E>),
}

fn majorant(e: &E) -> Result<i128, String> {
    match e {
        E::C(z) => Ok(i128::from(z.unsigned_abs())),
        E::V(_) => Ok(1),
        E::A(a, b) => majorant(a)?
            .checked_add(majorant(b)?)
            .ok_or("majorant add".into()),
        E::M(a, b) => majorant(a)?
            .checked_mul(majorant(b)?)
            .ok_or("majorant mul".into()),
    }
}

fn collect_vars(e: &E, out: &mut std::collections::BTreeSet<u16>) {
    match e {
        E::C(_) => {}
        E::V(i) => {
            out.insert(*i);
        }
        E::A(a, b) | E::M(a, b) => {
            collect_vars(a, out);
            collect_vars(b, out);
        }
    }
}

fn vars_in_range(e: &E, bound: u16) -> Result<(), String> {
    match e {
        E::C(_) => Ok(()),
        E::V(i) => {
            if *i < bound {
                Ok(())
            } else {
                Err(format!("variable {i} is not below {bound}"))
            }
        }
        E::A(a, b) | E::M(a, b) => {
            vars_in_range(a, bound)?;
            vars_in_range(b, bound)
        }
    }
}

fn degree(e: &E) -> u32 {
    match e {
        E::C(_) => 0,
        E::V(_) => 1,
        E::A(a, b) => degree(a).max(degree(b)),
        E::M(a, b) => degree(a) + degree(b),
    }
}

fn add(a: E, b: E) -> E {
    E::A(Box::new(a), Box::new(b))
}
fn mul(a: E, b: E) -> E {
    E::M(Box::new(a), Box::new(b))
}
fn sq(e: E) -> E {
    mul(e.clone(), e)
}
fn var(i: u16) -> E {
    E::V(i)
}
fn sum_fin(n: usize, f: impl Fn(usize) -> E) -> E {
    let mut acc = E::C(0);
    for i in 0..n {
        acc = add(acc, f(i));
    }
    acc
}

fn a_re(r: usize, c: usize) -> u16 {
    ((r * 6 + c) * 2) as u16
}
fn a_im(r: usize, c: usize) -> u16 {
    a_re(r, c) + 1
}
fn b_re(r: usize, c: usize) -> u16 {
    72 + a_re(r, c)
}
fn b_im(r: usize, c: usize) -> u16 {
    b_re(r, c) + 1
}
fn v_re(i: usize) -> u16 {
    144 + 2 * i as u16
}
fn v_im(i: usize) -> u16 {
    v_re(i) + 1
}

fn bilin(i: u16, j: u16) -> E {
    mul(var(i), var(j))
}
fn sbilin(i: u16, j: u16) -> E {
    mul(E::C(-1), bilin(i, j))
}

fn six_re(u: &[u16; 6], v: &[u16; 6], p: &[u16; 6], q: &[u16; 6]) -> E {
    sum_fin(6, |r| add(bilin(u[r], v[r]), bilin(p[r], q[r])))
}
fn six_im(u: &[u16; 6], v: &[u16; 6], p: &[u16; 6], q: &[u16; 6]) -> E {
    sum_fin(6, |r| add(bilin(u[r], q[r]), sbilin(p[r], v[r])))
}
fn dev_sq(prob: E) -> E {
    let scaled = add(mul(E::C(6), prob), E::C(-1));
    sq(scaled)
}

fn off_pair(t: usize) -> (usize, usize) {
    let i = t / 5;
    let r = t % 5;
    let j = if r < i { r } else { r + 1 };
    (i, j)
}

fn diag_entry(re: &dyn Fn(usize, usize) -> u16, im: &dyn Fn(usize, usize) -> u16, i: usize) -> E {
    let acc = sum_fin(6, |r| add(sq(var(re(r, i))), sq(var(im(r, i)))));
    add(sq(add(acc, E::C(-1))), sq(E::C(0)))
}

fn off_entry(
    re: &dyn Fn(usize, usize) -> u16,
    im: &dyn Fn(usize, usize) -> u16,
    i: usize,
    j: usize,
) -> E {
    let u = std::array::from_fn(|r| re(r, i));
    let v = std::array::from_fn(|r| re(r, j));
    let p = std::array::from_fn(|r| im(r, i));
    let q = std::array::from_fn(|r| im(r, j));
    add(sq(six_re(&u, &v, &p, &q)), sq(six_im(&u, &v, &p, &q)))
}

fn gram(re: &dyn Fn(usize, usize) -> u16, im: &dyn Fn(usize, usize) -> u16) -> E {
    let diags = sum_fin(6, |i| diag_entry(re, im, i));
    let offs = sum_fin(30, |t| {
        let (i, j) = off_pair(t);
        off_entry(re, im, i, j)
    });
    add(diags, offs)
}

fn coord_prob(re: u16, im: u16) -> E {
    add(sq(var(re)), sq(var(im)))
}

fn six_prob(u: &[u16; 6], v: &[u16; 6], p: &[u16; 6], q: &[u16; 6]) -> E {
    add(sq(six_re(u, v, p, q)), sq(six_im(u, v, p, q)))
}

fn overlap(k: usize) -> E {
    let ij = ((k % 36) / 6, (k % 36) % 6);
    if k < 36 {
        dev_sq(coord_prob(a_re(ij.0, ij.1), a_im(ij.0, ij.1)))
    } else if k < 72 {
        dev_sq(coord_prob(b_re(ij.0, ij.1), b_im(ij.0, ij.1)))
    } else if k < 108 {
        let u = std::array::from_fn(|r| a_re(r, ij.0));
        let v = std::array::from_fn(|r| b_re(r, ij.1));
        let p = std::array::from_fn(|r| a_im(r, ij.0));
        let q = std::array::from_fn(|r| b_im(r, ij.1));
        dev_sq(six_prob(&u, &v, &p, &q))
    } else if k < 114 {
        let i = (k - 108) % 6;
        dev_sq(coord_prob(v_re(i), v_im(i)))
    } else if k < 120 {
        let i = (k - 108) % 6;
        let u = std::array::from_fn(|r| a_re(r, i));
        let v = std::array::from_fn(|r| v_re(r));
        let p = std::array::from_fn(|r| a_im(r, i));
        let q = std::array::from_fn(|r| v_im(r));
        dev_sq(six_prob(&u, &v, &p, &q))
    } else {
        let i = (k - 108) % 6;
        let u = std::array::from_fn(|r| b_re(r, i));
        let v = std::array::from_fn(|r| v_re(r));
        let p = std::array::from_fn(|r| b_im(r, i));
        let q = std::array::from_fn(|r| v_im(r));
        dev_sq(six_prob(&u, &v, &p, &q))
    }
}

fn residual() -> E {
    let g = add(gram(&a_re, &a_im), gram(&b_re, &b_im));
    let acc = sum_fin(6, |i| add(sq(var(v_re(i))), sq(var(v_im(i)))));
    let vec = sq(add(acc, E::C(-1)));
    let overlaps = sum_fin(126, overlap);
    add(g, add(vec, overlaps))
}

fn check_layout_and_tree() -> Result<(), String> {
    same_i128("aIm(5,5)", i128::from(a_im(5, 5)), 71)?;
    same_i128("bIm(5,5)", i128::from(b_im(5, 5)), 143)?;
    same_i128("vIm(5)", i128::from(v_im(5)), 155)?;
    let mut seen = BTreeMap::<(usize, usize), usize>::new();
    for t in 0..30 {
        let (i, j) = off_pair(t);
        if i == j || i >= 6 || j >= 6 {
            return Err(format!("off-pair {t} -> ({i},{j})"));
        }
        *seen.entry((i, j)).or_insert(0) += 1;
    }
    if seen.len() != 30 || seen.values().any(|n| *n != 1) {
        return Err(format!("off-pair census {}", seen.len()));
    }
    for k in 108..114 {
        let i = (k - 108) % 6;
        let mut vars = std::collections::BTreeSet::new();
        collect_vars(&overlap(k), &mut vars);
        let expect = std::collections::BTreeSet::from([v_re(i), v_im(i)]);
        if vars != expect {
            return Err(format!("standard-basis overlap {k} slots {vars:?}"));
        }
    }
    for k in 114..120 {
        let i = (k - 108) % 6;
        let mut vars = std::collections::BTreeSet::new();
        collect_vars(&overlap(k), &mut vars);
        for r in 0..6 {
            for slot in [a_re(r, i), a_im(r, i), v_re(r), v_im(r)] {
                if !vars.contains(&slot) {
                    return Err(format!("A-with-v overlap {k} misses slot {slot}"));
                }
            }
        }
    }
    for k in 120..126 {
        let i = (k - 108) % 6;
        let mut vars = std::collections::BTreeSet::new();
        collect_vars(&overlap(k), &mut vars);
        for r in 0..6 {
            for slot in [b_re(r, i), b_im(r, i), v_re(r), v_im(r)] {
                if !vars.contains(&slot) {
                    return Err(format!("B-with-v overlap {k} misses slot {slot}"));
                }
            }
        }
    }
    let tree = residual();
    vars_in_range(&tree, 156)?;
    let maj = majorant(&tree)?;
    let (_, _, total) = paper_parts()?;
    if maj > total {
        return Err(mismatch("residual majorant <= paper sum", maj, total));
    }
    let deg = degree(&tree);
    if deg > 8 {
        return Err(mismatch("residual tree degree", deg, 8));
    }
    Ok(())
}

type Poly = BTreeMap<Vec<u16>, i128>;

fn poly_insert(dst: &mut Poly, m: Vec<u16>, c: i128) -> Result<(), String> {
    if c == 0 {
        return Ok(());
    }
    let next = dst
        .get(&m)
        .copied()
        .unwrap_or(0)
        .checked_add(c)
        .ok_or("poly insert")?;
    if next == 0 {
        dst.remove(&m);
    } else {
        dst.insert(m, next);
    }
    Ok(())
}

fn poly_add(dst: &mut Poly, src: &Poly) -> Result<(), String> {
    for (m, c) in src {
        poly_insert(dst, m.clone(), *c)?;
    }
    Ok(())
}

fn poly_mul(a: &Poly, b: &Poly) -> Result<Poly, String> {
    let mut out = Poly::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let mut m = ma.clone();
            m.extend(mb.iter().copied());
            m.sort_unstable();
            let c = ca.checked_mul(*cb).ok_or("poly mul")?;
            poly_insert(&mut out, m, c)?;
        }
    }
    Ok(out)
}

fn poly_var(i: u16) -> Poly {
    Poly::from([(vec![i], 1)])
}

fn poly_const(c: i128) -> Result<Poly, String> {
    let mut p = Poly::new();
    poly_insert(&mut p, vec![], c)?;
    Ok(p)
}

fn poly_scale(k: i128, p: &Poly) -> Result<Poly, String> {
    let mut out = Poly::new();
    for (m, c) in p {
        let v = k.checked_mul(*c).ok_or("scale")?;
        if v != 0 {
            out.insert(m.clone(), v);
        }
    }
    Ok(out)
}

fn mono(var_ix: u16, pow: usize, c: i128) -> Poly {
    let mut p = Poly::new();
    if c != 0 {
        p.insert(vec![var_ix; pow], c);
    }
    p
}

fn l1(p: &Poly) -> Result<i128, String> {
    let mut s = 0i128;
    for c in p.values() {
        s = s.checked_add(c.unsigned_abs() as i128).ok_or("l1")?;
    }
    Ok(s)
}

fn check_overlap_expansions() -> Result<(), String> {
    let x = mono(0, 2, 1);
    let y = mono(1, 2, 1);
    let mut prob = x;
    poly_add(&mut prob, &y)?;
    let six = poly_scale(6, &prob)?;
    let mut shifted = six;
    poly_add(&mut shifted, &mono(0, 0, -1))?;
    let sq = poly_mul(&shifted, &shifted)?;
    same_i128("coordinate (6(x^2+y^2)-1)^2 combined l1", l1(&sq)?, 169)?;

    let mut re = Poly::new();
    let mut im = Poly::new();
    for r in 0..6 {
        let u = (4 * r) as u16;
        let v = u + 1;
        let p = u + 2;
        let q = u + 3;
        let mut uv = vec![u, v];
        uv.sort_unstable();
        poly_add(&mut re, &Poly::from([(uv, 1)]))?;
        let mut pq = vec![p, q];
        pq.sort_unstable();
        poly_add(&mut re, &Poly::from([(pq, 1)]))?;
        let mut uq = vec![u, q];
        uq.sort_unstable();
        poly_add(&mut im, &Poly::from([(uq, 1)]))?;
        let mut pv = vec![p, v];
        pv.sort_unstable();
        poly_add(&mut im, &Poly::from([(pv, -1)]))?;
    }
    let re2 = poly_mul(&re, &re)?;
    let im2 = poly_mul(&im, &im)?;
    let mut prob = re2;
    poly_add(&mut prob, &im2)?;
    let six = poly_scale(6, &prob)?;
    let mut shifted = six;
    poly_add(&mut shifted, &mono(0, 0, -1))?;
    let expanded = poly_mul(&shifted, &shifted)?;
    let twelve_sq = 12i128 * 12;
    let loose = 6 * 2 * twelve_sq + 1;
    let loose_sq = loose * loose;
    let tree = {
        let u = std::array::from_fn(|r| (4 * r) as u16);
        let v = std::array::from_fn(|r| u[r] + 1);
        let p = std::array::from_fn(|r| u[r] + 2);
        let q = std::array::from_fn(|r| u[r] + 3);
        dev_sq(six_prob(&u, &v, &p, &q))
    };
    same_i128("six-term tree majorant", majorant(&tree)?, loose_sq)?;
    let combined = l1(&expanded)?;
    if combined > loose_sq {
        return Err(mismatch(
            "six-term combined l1 <= majorant",
            combined,
            loose_sq,
        ));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CT {
    a: i128,
    t: i128,
}

fn deriv_ct(p: &[CT]) -> Vec<CT> {
    p.iter()
        .enumerate()
        .skip(1)
        .map(|(k, c)| CT {
            a: c.a * k as i128,
            t: c.t * k as i128,
        })
        .collect()
}

fn eval_horner(p: &[i128], s: i128) -> i128 {
    let mut acc = 0i128;
    for c in p.iter().rev() {
        acc = c + s * acc;
    }
    acc
}

fn check_univariate() -> Result<(), String> {
    for k in 0..=8 {
        let mut p = vec![CT { a: 0, t: 0 }; 11];
        p[k].a = 10;
        p[10].t = 1;
        let d = deriv_ct(&p);
        let mut expected = vec![CT { a: 0, t: 0 }; 10];
        if k > 0 {
            expected[k - 1].a = 10 * k as i128;
        }
        expected[9].t = 10;
        if d != expected {
            return Err(format!(
                "cleared derivative at degree {k}: {d:?} vs {expected:?}"
            ));
        }
    }
    for s in [1i128, -1] {
        let mut pow = 1i128;
        for k in 0..=10 {
            let mono = {
                let mut v = vec![0i128; k + 1];
                v[k] = 1;
                v
            };
            let ev = eval_horner(&mono, s);
            if ev != pow {
                return Err(mismatch(&format!("Horner of x^{k} at {s}"), ev, pow));
            }
            pow *= s;
        }
    }
    let wide = [3i128, 0, -2];
    let wide_l1: i128 = wide.iter().map(|c| c.abs()).sum();
    if wide_l1 == 1 {
        return Err("l1 witness is 1".into());
    }
    for s in [1i128, -1] {
        let ev = eval_horner(&wide, s);
        if ev.abs() > wide_l1 {
            return Err(mismatch("Horner abs <= coefficient l1", ev.abs(), wide_l1));
        }
    }
    let accepts = |e: usize, rule: &[i128]| (e - 9) + rule.len() + 2 <= e + 1;
    let rule8 = vec![1i128; 8];
    let rule9 = vec![1i128; 9];
    for e in [9usize, 1258] {
        if !accepts(e, &rule8) {
            return Err(format!(
                "replacement boundary e={e} len={} must hold",
                rule8.len()
            ));
        }
        if accepts(e, &rule9) {
            return Err(format!("replacement e={e} len={} must fail", rule9.len()));
        }
    }
    for m in 0..=156 {
        if 8 * m + 10 > 1258 {
            return Err(format!("initial degree at m={m}"));
        }
    }
    Ok(())
}

fn check_six_square_and_strictness() -> Result<(), String> {
    use num_rational::Ratio;
    type R = Ratio<i128>;
    let lin = [R::from_integer(-1), R::from_integer(6)];
    let mut left = vec![R::from_integer(0); 3];
    for (i, a) in lin.iter().enumerate() {
        for (j, b) in lin.iter().enumerate() {
            left[i + j] += a * b;
        }
    }
    let dev = [R::new(-1, 6), R::from_integer(1)];
    let mut dev_sq = vec![R::from_integer(0); 3];
    for (i, a) in dev.iter().enumerate() {
        for (j, b) in dev.iter().enumerate() {
            dev_sq[i + j] += a * b;
        }
    }
    let right: Vec<R> = dev_sq.iter().map(|c| *c * R::from_integer(36)).collect();
    if left != right {
        return Err(format!("(6x-1)^2 vs 36(x-1/6)^2: {left:?} vs {right:?}"));
    }
    let four = 2i128 * 2;
    let margin = 360 * (126 * four);
    same_i128("181440 from 360*126*(2*2)", margin, 181_440)?;
    let million = pow10_small(6)?;
    if margin >= million {
        return Err(mismatch("181440 < 10^6", margin, million));
    }
    let gap = 6400i128 * 2 - 12_756;
    if gap != 44 {
        return Err(mismatch("strictness gap", gap, 44));
    }
    if 6 >= gap {
        return Err(mismatch("6 < 44", 6, gap));
    }
    let eight = 8 * pow10_small(9)?;
    let e10 = pow10_small(10)?;
    if eight >= e10 {
        return Err(mismatch("8*10^9 < 10^10", eight, e10));
    }
    let times = 10 * 1258;
    same_i128("10*1258", times, 12_580)?;
    let n_exp = 156i128;
    if e10 + n_exp >= 2 * e10 {
        return Err(mismatch("10^10+156 < 2*10^10", e10 + n_exp, 2 * e10));
    }
    let ratio = e10 / pow10_small(9)?;
    if 2 >= ratio {
        return Err(mismatch("2 < 10", 2, ratio));
    }
    let exp_12590 = times + ratio;
    same_i128("12580 + ratio", exp_12590, 12_590)?;
    let exp_12591 = exp_12590 + 1;
    let base9 = ratio - 1;
    let exp_12600 = exp_12591 + base9;
    if exp_12591 >= exp_12600 {
        return Err(mismatch("12591 < 12600", exp_12591, exp_12600));
    }
    let lo_k = exp_12591 - times;
    let hi_k = exp_12600 - times;
    if !(0 < lo_k && lo_k < hi_k && hi_k <= 30) {
        return Err(format!("power window {lo_k}..{hi_k}"));
    }
    let p_lo = pow10_small(lo_k as u32)?;
    let p_hi = pow10_small(hi_k as u32)?;
    if p_lo >= p_hi {
        return Err(mismatch("power helper on the exponent gap", p_lo, p_hi));
    }
    let exp_12756 = exp_12600 + n_exp;
    same_i128("12600+156", exp_12756, 12_756)?;
    if n_exp <= 0 || base9 >= ratio {
        return Err(mismatch("9 < 10 at a positive exponent", base9, ratio));
    }
    let mut p9 = 1i128;
    let mut p10 = 1i128;
    let mut steps = 0i128;
    while steps < n_exp {
        match (p9.checked_mul(base9), p10.checked_mul(ratio)) {
            (Some(a), Some(b)) if a < b => {
                p9 = a;
                p10 = b;
                steps += 1;
            }
            (Some(_), Some(_)) => {
                return Err(format!("9^{} is not below 10^{}", steps + 1, steps + 1));
            }
            _ => break,
        }
    }
    if steps == 0 || p9 >= p10 {
        return Err(format!("monotone power step stopped at {steps}"));
    }
    if steps < n_exp && p9.checked_mul(base9).is_some() && p10.checked_mul(ratio).is_some() {
        return Err("monotone loop stopped while both powers still fit".into());
    }
    Ok(())
}

fn decode126(k: usize) -> (usize, usize, usize, usize) {
    if k < 108 {
        let pair = k / 36;
        let rem = k % 36;
        let r = if pair == 2 { 1 } else { 0 };
        let s = if pair == 0 { 1 } else { 2 };
        (r, s, rem / 6, rem % 6)
    } else {
        let t = k - 108;
        (t / 6, 3, t % 6, 0)
    }
}

fn encode126(r: usize, s: usize, i: usize, j: usize) -> usize {
    if s == 3 {
        108 + r * 6 + i
    } else if r == 0 {
        if s == 1 {
            i * 6 + j
        } else {
            36 + i * 6 + j
        }
    } else {
        72 + i * 6 + j
    }
}

fn check_index_roundtrip() -> Result<(), String> {
    for k in 0..126 {
        let (r, s, i, j) = decode126(k);
        let back = encode126(r, s, i, j);
        if back != k || r >= s || s > 3 || i >= 6 || j >= 6 {
            return Err(format!("index {k} -> ({r},{s},{i},{j}) -> {back}"));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Eis {
    a: i32,
    b: i32,
}

fn eis_add(x: Eis, y: Eis) -> Eis {
    Eis {
        a: x.a + y.a,
        b: x.b + y.b,
    }
}
fn eis_mul(x: Eis, y: Eis) -> Eis {
    Eis {
        a: x.a * y.a - x.b * y.b,
        b: x.a * y.b + x.b * y.a - x.b * y.b,
    }
}
fn eis_star(x: Eis) -> Eis {
    Eis {
        a: x.a - x.b,
        b: -x.b,
    }
}
fn omega_pow(n: i32) -> Eis {
    match n.rem_euclid(3) {
        0 => Eis { a: 1, b: 0 },
        1 => Eis { a: 0, b: 1 },
        _ => Eis { a: -1, b: -1 },
    }
}

type Laur = BTreeMap<[i32; 6], Eis>;

fn reduce_exp(mut e: [i32; 6]) -> [i32; 6] {
    for i in 0..3 {
        if e[2 * i] > 0 && e[2 * i + 1] > 0 {
            let m = e[2 * i].min(e[2 * i + 1]);
            e[2 * i] -= m;
            e[2 * i + 1] -= m;
        } else if e[2 * i] < 0 && e[2 * i + 1] < 0 {
            let m = (-e[2 * i]).min(-e[2 * i + 1]);
            e[2 * i] += m;
            e[2 * i + 1] += m;
        }
    }
    e
}

fn laur_add(dst: &mut Laur, exp: [i32; 6], c: Eis) {
    if c == (Eis { a: 0, b: 0 }) {
        return;
    }
    let exp = reduce_exp(exp);
    let next = dst.get(&exp).copied().map(|z| eis_add(z, c)).unwrap_or(c);
    if next == (Eis { a: 0, b: 0 }) {
        dst.remove(&exp);
    } else {
        dst.insert(exp, next);
    }
}

fn laur_mul(x: &Laur, y: &Laur) -> Laur {
    let mut out = Laur::new();
    for (ex, cx) in x {
        for (ey, cy) in y {
            let mut e = [0i32; 6];
            for i in 0..6 {
                e[i] = ex[i] + ey[i];
            }
            laur_add(&mut out, e, eis_mul(*cx, *cy));
        }
    }
    out
}

fn laur_star(p: &Laur) -> Laur {
    let mut out = Laur::new();
    for (e, c) in p {
        let mut s = [0i32; 6];
        for i in 0..3 {
            s[2 * i] = e[2 * i + 1];
            s[2 * i + 1] = e[2 * i];
        }
        laur_add(&mut out, s, eis_star(*c));
    }
    out
}

fn k_entry(j: i32, a: i32, l: i32, b: i32) -> Laur {
    let mut p = Laur::new();
    let mut exp = [0i32; 6];
    exp[2 * j as usize + 1] = b;
    let sign = if (a * b).rem_euclid(2) == 0 {
        Eis { a: 1, b: 0 }
    } else {
        Eis { a: -1, b: 0 }
    };
    laur_add(&mut p, exp, eis_mul(omega_pow(j * l), sign));
    p
}

fn check_k_xi() -> Result<(), String> {
    for j in 0..3 {
        for a in 0..2 {
            for l in 0..3 {
                for b in 0..2 {
                    let e = k_entry(j, a, l, b);
                    let flat = laur_mul(&laur_star(&e), &e);
                    let mut expect = Laur::new();
                    laur_add(&mut expect, [0; 6], Eis { a: 1, b: 0 });
                    if flat != expect {
                        return Err(format!("K flatness at ({j}, {a}, {l}, {b}): {flat:?}"));
                    }
                }
            }
        }
    }
    for c1 in 0..6 {
        for c2 in 0..6 {
            let l1 = (c1 / 2) as i32;
            let b1 = (c1 % 2) as i32;
            let l2 = (c2 / 2) as i32;
            let b2 = (c2 % 2) as i32;
            let mut sum = Laur::new();
            for j in 0..3 {
                for a in 0..2 {
                    let left = laur_star(&k_entry(j, a, l1, b1));
                    let right = k_entry(j, a, l2, b2);
                    for (e, c) in laur_mul(&left, &right) {
                        laur_add(&mut sum, e, c);
                    }
                }
            }
            let mut expect = Laur::new();
            if c1 == c2 {
                laur_add(&mut expect, [0; 6], Eis { a: 6, b: 0 });
            }
            if sum != expect {
                return Err(format!("K column gram {c1},{c2}: {sum:?}"));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Lin(pub [i32; 12]);

fn lin_zero() -> Lin {
    Lin([0; 12])
}
fn lin_var(i: usize) -> Lin {
    let mut c = [0; 12];
    c[i] = 1;
    Lin(c)
}
fn lin_add(x: Lin, y: Lin) -> Lin {
    let mut c = [0; 12];
    for i in 0..12 {
        c[i] = x.0[i] + y.0[i];
    }
    Lin(c)
}
fn lin_scale(k: i32, x: Lin) -> Lin {
    Lin(x.0.map(|c| k * c))
}
fn lin_sub(x: Lin, y: Lin) -> Lin {
    lin_add(x, lin_scale(-1, y))
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct EisL {
    re: Lin,
    im: Lin,
}

fn eis_l_add(x: EisL, y: EisL) -> EisL {
    EisL {
        re: lin_add(x.re, y.re),
        im: lin_add(x.im, y.im),
    }
}
fn eis_l_scale(c: Eis, z: EisL) -> EisL {
    EisL {
        re: lin_sub(lin_scale(c.a, z.re), lin_scale(c.b, z.im)),
        im: lin_sub(
            lin_add(lin_scale(c.a, z.im), lin_scale(c.b, z.re)),
            lin_scale(c.b, z.im),
        ),
    }
}
fn eis_l_var(slot: usize) -> EisL {
    EisL {
        re: lin_var(2 * slot),
        im: lin_var(2 * slot + 1),
    }
}

fn check_fourier() -> Result<(), String> {
    for i in 0..3 {
        for j in 0..3 {
            let mut acc = Eis { a: 0, b: 0 };
            for ell in 0..3 {
                let term = eis_mul(omega_pow(i * ell), eis_star(omega_pow(j * ell)));
                acc = eis_add(acc, term);
            }
            let expect = if i == j {
                Eis { a: 3, b: 0 }
            } else {
                Eis { a: 0, b: 0 }
            };
            if acc != expect {
                return Err(format!("Fourier gram {i},{j}: {acc:?}"));
            }
        }
    }
    check_distrib_and_recon()
}

fn sym_mul_basis() -> Result<(), String> {
    fn add(x: &Poly, y: &Poly) -> Result<Poly, String> {
        let mut out = x.clone();
        poly_add(&mut out, y)?;
        Ok(out)
    }
    fn sub(x: &Poly, y: &Poly) -> Result<Poly, String> {
        let mut out = x.clone();
        poly_add(&mut out, &poly_scale(-1, y)?)?;
        Ok(out)
    }
    let a = poly_var(0);
    let b = poly_var(1);
    let c = poly_var(2);
    let d = poly_var(3);
    let e = poly_var(4);
    let f = poly_var(5);
    let yz_re = add(&c, &e)?;
    let yz_im = add(&d, &f)?;
    let lhs_re = sub(&poly_mul(&a, &yz_re)?, &poly_mul(&b, &yz_im)?)?;
    let lhs_im = sub(
        &add(&poly_mul(&a, &yz_im)?, &poly_mul(&b, &yz_re)?)?,
        &poly_mul(&b, &yz_im)?,
    )?;
    let xy_re = sub(&poly_mul(&a, &c)?, &poly_mul(&b, &d)?)?;
    let xy_im = sub(
        &add(&poly_mul(&a, &d)?, &poly_mul(&b, &c)?)?,
        &poly_mul(&b, &d)?,
    )?;
    let xz_re = sub(&poly_mul(&a, &e)?, &poly_mul(&b, &f)?)?;
    let xz_im = sub(
        &add(&poly_mul(&a, &f)?, &poly_mul(&b, &e)?)?,
        &poly_mul(&b, &f)?,
    )?;
    let rhs_re = add(&xy_re, &xz_re)?;
    let rhs_im = add(&xy_im, &xz_im)?;
    if lhs_re != rhs_re || lhs_im != rhs_im {
        return Err("eMul distributivity coefficients differ".into());
    }
    let three_re = poly_mul(&poly_const(3)?, &a)?;
    let three_im = poly_mul(&poly_const(3)?, &b)?;
    let mut expect_re = Poly::new();
    poly_insert(&mut expect_re, vec![0], 3)?;
    let mut expect_im = Poly::new();
    poly_insert(&mut expect_im, vec![1], 3)?;
    if three_re != expect_re || three_im != expect_im {
        return Err("3*(a,b) coefficients are not (3a, 3b)".into());
    }
    let x = Eis { a: 4, b: -5 };
    if x.a == 0 && x.b == 0 {
        return Err("witness x is zero".into());
    }
    let y = Eis { a: -x.a, b: -x.b };
    let sum = eis_add(x, y);
    if sum.a != 0 || sum.b != 0 {
        return Err(format!("eis_add(x, y) = ({}, {})", sum.a, sum.b));
    }
    if y.a != -x.a || y.b != -x.b {
        return Err(format!(
            "y ({}, {}) is not -x ({}, {})",
            y.a, y.b, -x.a, -x.b
        ));
    }
    let other = eis_add(x, Eis { a: 1, b: 1 });
    if other.a == 0 && other.b == 0 {
        return Err("eis_add returned zero for a pair that is not opposite".into());
    }
    Ok(())
}

fn check_distrib_and_recon() -> Result<(), String> {
    sym_mul_basis()?;
    let c: [EisL; 3] = [eis_l_var(0), eis_l_var(1), eis_l_var(2)];
    let zero_l = EisL {
        re: lin_zero(),
        im: lin_zero(),
    };
    let apply_cols = |cols: &[EisL; 3]| {
        let mut out = [zero_l; 3];
        for ell in 0..3 {
            for j in 0..3 {
                let term = eis_l_scale(omega_pow((j * ell) as i32), cols[j]);
                out[ell] = eis_l_add(out[ell], term);
            }
        }
        out
    };
    let adjoint = |modes: &[EisL; 3], m: usize| {
        let mut adj = zero_l;
        for ell in 0..3 {
            let coeff = eis_star(omega_pow((m * ell) as i32));
            adj = eis_l_add(adj, eis_l_scale(coeff, modes[ell]));
        }
        adj
    };
    let apply = apply_cols(&c);
    for m in 0..3 {
        let scaled = eis_l_scale(Eis { a: 3, b: 0 }, c[m]);
        if adjoint(&apply, m) != scaled {
            return Err(format!("Fourier reconstruction at {m}"));
        }
    }
    let spike = [eis_l_var(3), zero_l, zero_l];
    let ft_spike = apply_cols(&spike);
    if ft_spike.iter().any(|z| *z != spike[0]) {
        return Err("Fourier transform of (d0, 0, 0) is not d0 at every mode".into());
    }
    let v = eis_l_var(4);
    if v == zero_l {
        return Err("character witness v is zero".into());
    }
    let ft_orient = apply_cols(&[zero_l, v, zero_l]);
    if ft_orient[1] != eis_l_scale(Eis { a: 0, b: 1 }, v) {
        return Err("mode 1 of (0, v, 0) is not (0, 1)·v".into());
    }
    if ft_orient[2] != eis_l_scale(Eis { a: -1, b: -1 }, v) {
        return Err("mode 2 of (0, v, 0) is not (-1, -1)·v".into());
    }
    let d0 = [eis_l_var(0), eis_l_var(1), eis_l_var(2)];
    let d1 = [eis_l_var(3), eis_l_var(4), eis_l_var(5)];
    let mut sum_cols = [zero_l; 3];
    for j in 0..3 {
        sum_cols[j] = eis_l_add(d0[j], d1[j]);
    }
    let ft_sum = apply_cols(&sum_cols);
    for m in 0..3 {
        if sum_cols[m] == zero_l {
            return Err(format!(
                "d0 + d1 component {m} is zero before the transform"
            ));
        }
        let three = eis_l_scale(Eis { a: 3, b: 0 }, sum_cols[m]);
        if adjoint(&ft_sum, m) != three {
            return Err(format!("reconstruction of d0 + d1 at {m}"));
        }
    }
    let left = [zero_l, eis_l_var(3), eis_l_var(4)];
    let right = [eis_l_var(5), zero_l, zero_l];
    let mut mixed = [zero_l; 3];
    for j in 0..3 {
        mixed[j] = eis_l_add(left[j], right[j]);
    }
    let ft_mixed = apply_cols(&mixed);
    if ft_mixed.iter().all(|z| *z == zero_l) {
        return Err("Fourier transform of an independent pair vanished".into());
    }
    for m in 0..3 {
        let three = eis_l_scale(Eis { a: 3, b: 0 }, mixed[m]);
        if adjoint(&ft_mixed, m) != three {
            return Err(format!("reconstruction of an independent pair at {m}"));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Phi6 {
    a: i32,
    b: i32,
}

fn phi_mul(x: Phi6, y: Phi6) -> Phi6 {
    Phi6 {
        a: x.a * y.a - x.b * y.b,
        b: x.a * y.b + x.b * y.a + x.b * y.b,
    }
}
fn phi_add(x: Phi6, y: Phi6) -> Phi6 {
    Phi6 {
        a: x.a + y.a,
        b: x.b + y.b,
    }
}
fn phi_star(x: Phi6) -> Phi6 {
    Phi6 {
        a: x.a + x.b,
        b: -x.b,
    }
}
fn zeta_pow(n: i32) -> Phi6 {
    let mut z = Phi6 { a: 1, b: 0 };
    let step = Phi6 { a: 0, b: 1 };
    for _ in 0..n.rem_euclid(6) {
        z = phi_mul(z, step);
    }
    z
}

/// Labeled order-6 Fourier matrix. Its row sums, column sums, quotient units,
/// and distinct-row quotient sums are properties of this matrix. They are not
/// coefficient identities of a generic border substitution.
fn check_fourier6_example() -> Result<(), String> {
    let mut h = [[Phi6 { a: 0, b: 0 }; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            h[r][c] = zeta_pow((r * c) as i32);
        }
    }
    for r in 0..6 {
        let mut sum = Phi6 { a: 0, b: 0 };
        for c in 0..6 {
            sum = phi_add(sum, h[r][c]);
        }
        let expect = if r == 0 {
            Phi6 { a: 6, b: 0 }
        } else {
            Phi6 { a: 0, b: 0 }
        };
        if sum != expect {
            return Err(format!("Fourier6 row {r} sum {sum:?}"));
        }
    }
    for c in 0..6 {
        let mut sum = Phi6 { a: 0, b: 0 };
        for r in 0..6 {
            sum = phi_add(sum, h[r][c]);
        }
        let expect = if c == 0 {
            Phi6 { a: 6, b: 0 }
        } else {
            Phi6 { a: 0, b: 0 }
        };
        if sum != expect {
            return Err(format!("Fourier6 column {c} sum {sum:?}"));
        }
    }
    for r in 0..6 {
        for s in 0..6 {
            if r == s {
                continue;
            }
            let mut sum = Phi6 { a: 0, b: 0 };
            for c in 0..6 {
                let u = phi_mul(phi_star(h[r][c]), h[s][c]);
                let norm = phi_mul(phi_star(u), u);
                if norm != (Phi6 { a: 1, b: 0 }) {
                    return Err(format!("Fourier6 quotient unit ({r}, {s}, {c}) {norm:?}"));
                }
                sum = phi_add(sum, u);
            }
            if sum != (Phi6 { a: 0, b: 0 }) {
                return Err(format!("Fourier6 quotient sum ({r}, {s}) {sum:?}"));
            }
        }
    }
    let mut s00 = Phi6 { a: 0, b: 0 };
    for c in 0..6 {
        s00 = phi_add(s00, phi_mul(phi_star(h[0][c]), h[c][0]));
    }
    if s00 != (Phi6 { a: 6, b: 0 }) {
        return Err(format!("Fourier6 S_00 {s00:?}"));
    }
    let norm = phi_mul(phi_star(s00), s00);
    if norm == (Phi6 { a: 1, b: 0 }) || norm != (Phi6 { a: 36, b: 0 }) {
        return Err(format!("Fourier6 S_00 norm {norm:?}"));
    }
    Ok(())
}

fn check_border_cross() -> Result<(), String> {
    fn k_entry(c: usize, j: usize) -> Result<Poly, String> {
        if c == 0 || j == 0 {
            poly_const(1)
        } else {
            Ok(poly_var(((c - 1) * 5 + (j - 1)) as u16))
        }
    }
    fn h_entry(r: usize, c: usize) -> Result<Poly, String> {
        if r == 0 || c == 0 {
            poly_const(1)
        } else {
            Ok(poly_var((25 + (r - 1) * 5 + (c - 1)) as u16))
        }
    }
    let one = poly_const(1)?;
    let six = poly_const(6)?;
    let mut row0 = Poly::new();
    for c in 0..6 {
        poly_add(&mut row0, &h_entry(0, c)?)?;
    }
    if row0 != six {
        return Err("dephased first row sum is not the constant 6".into());
    }
    let mut col0 = Poly::new();
    for r in 0..6 {
        poly_add(&mut col0, &h_entry(r, 0)?)?;
    }
    if col0 != six {
        return Err("dephased first column sum is not the constant 6".into());
    }
    for r in 1..6 {
        let mut row = Poly::new();
        let mut orth = Poly::new();
        let mut expect = poly_const(1)?;
        for c in 0..6 {
            let entry = h_entry(r, c)?;
            poly_add(&mut row, &entry)?;
            poly_add(&mut orth, &poly_mul(&h_entry(0, c)?, &entry)?)?;
            if c != 0 {
                poly_add(&mut expect, &poly_var((25 + (r - 1) * 5 + (c - 1)) as u16))?;
            }
        }
        if row != orth || row != expect || row == Poly::new() {
            return Err(format!("row {r} border rewrite is not the free-entry sum"));
        }
    }
    for c in 1..6 {
        let mut col = Poly::new();
        let mut orth = Poly::new();
        let mut expect = poly_const(1)?;
        for r in 0..6 {
            let entry = h_entry(r, c)?;
            poly_add(&mut col, &entry)?;
            poly_add(&mut orth, &poly_mul(&h_entry(r, 0)?, &entry)?)?;
            if r != 0 {
                poly_add(&mut expect, &poly_var((25 + (r - 1) * 5 + (c - 1)) as u16))?;
            }
        }
        if col != orth || col != expect || col == Poly::new() {
            return Err(format!(
                "column {c} border rewrite is not the free-entry sum"
            ));
        }
    }
    for j in 0..6 {
        let mut cross = Poly::new();
        let mut col = Poly::new();
        let mut expect = if j == 0 {
            poly_const(0)?
        } else {
            poly_const(1)?
        };
        for c in 0..6 {
            let k = k_entry(c, j)?;
            poly_add(&mut col, &k)?;
            poly_add(&mut cross, &poly_mul(&h_entry(0, c)?, &k)?)?;
            if j == 0 {
                poly_add(&mut expect, &poly_const(1)?)?;
            } else if c != 0 {
                poly_add(&mut expect, &poly_var(((c - 1) * 5 + (j - 1)) as u16))?;
            }
        }
        if cross != col || cross != expect {
            return Err(format!("S_0{j} differs from the K column sum"));
        }
    }
    let mut s00 = Poly::new();
    for c in 0..6 {
        poly_add(&mut s00, &k_entry(c, 0)?)?;
    }
    if s00 != six {
        return Err("S_00 is not the constant 6".into());
    }
    let norm = poly_mul(&s00, &s00)?;
    let thirty_six = poly_const(36)?;
    if norm == one || norm != thirty_six {
        return Err(format!("S_00 squared modulus {norm:?}"));
    }
    let z = h_entry(1, 1)?;
    if poly_mul(&z, &z)? == one {
        return Err("a free entry was treated as a unit".into());
    }
    if poly_mul(&h_entry(0, 0)?, &h_entry(0, 0)?)? != one {
        return Err("border quotient is not the constant 1".into());
    }
    let mut quot = Poly::new();
    for c in 0..6 {
        poly_add(&mut quot, &poly_mul(&h_entry(1, c)?, &h_entry(2, c)?)?)?;
    }
    if quot == Poly::new() {
        return Err("generic distinct-row quotient sum was the zero polynomial".into());
    }
    Ok(())
}

fn check_residual_reading() -> Result<(), String> {
    use num_rational::Ratio;
    type R = Ratio<i128>;
    let sixth = R::new(1, 6);
    let probs = [sixth; 126];
    let dev_of = |table: &[R; 126]| {
        let mut dev = R::from_integer(0);
        for p in table {
            let d = *p - sixth;
            dev += d * d;
        }
        dev
    };
    let residual10 = |gram: R, dev: R| R::from_integer(10) * gram + R::from_integer(360) * dev;
    let gram = R::from_integer(0);
    let residual = residual10(gram, dev_of(&probs));
    if residual != R::from_integer(0) {
        return Err(format!(
            "residual10 of the constant 1/6 reading is {residual}"
        ));
    }
    let mut shifted_probs = probs;
    shifted_probs[0] = R::new(1, 3);
    let shifted = residual10(gram, dev_of(&shifted_probs));
    if shifted != R::from_integer(10) {
        return Err(format!(
            "residual10 of one shifted probability is {shifted}"
        ));
    }
    let flat = residual10(R::from_integer(1), dev_of(&probs));
    if flat != R::from_integer(10) {
        return Err(format!(
            "residual10 of gram defect 1 at probability 1/6 is {flat}"
        ));
    }
    Ok(())
}

pub fn verify_gap_identities() -> Result<(), String> {
    check_paper_integer()?;
    check_layout_and_tree()?;
    check_overlap_expansions()?;
    check_univariate()?;
    check_six_square_and_strictness()?;
    check_index_roundtrip()?;
    check_k_xi()?;
    check_fourier()?;
    Ok(())
}

pub fn verify_pair_identities() -> Result<(), String> {
    check_fourier6_example()?;
    check_border_cross()?;
    Ok(())
}

pub fn verify_all() -> Result<(), String> {
    verify_gap_identities()?;
    verify_pair_identities()?;
    check_residual_reading()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::verify_all;

    #[test]
    fn mub_gap_identities_hold() {
        verify_all().unwrap_or_else(|err| panic!("{err}"));
    }
}
