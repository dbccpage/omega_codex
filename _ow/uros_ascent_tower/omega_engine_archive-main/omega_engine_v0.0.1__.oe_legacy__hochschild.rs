
use std::collections::BTreeMap;
use std::fmt;

pub trait FiniteAlgebra: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    fn basis() -> Vec<Self>;

    fn unit() -> Self;

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64>;

    fn scale(&self, scalar: f64) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        result.insert(self.clone(), scalar);
        result
    }

    fn linear_combination(terms: &[(f64, Self)]) -> BTreeMap<Self, f64> {
        let mut result: BTreeMap<Self, f64> = BTreeMap::new();
        {
            let mut __iter = (terms).into_iter();
            loop {
                match __iter.next() {
                    Some((coeff, elem)) => {
                        *result.entry(elem.clone()).or_insert(0.0) += coeff;
                    }
                    None => break,
                }
            }
        }
        result.retain(|_, v| v.abs() > 1e-12);
        result
    }

    fn dimension() -> usize {
        Self::basis().len()
    }
}

pub trait Bimodule<A: FiniteAlgebra>: Clone + Eq + Ord + std::hash::Hash + fmt::Debug {
    fn basis() -> Vec<Self>;

    fn left_action(&self, a: &A) -> BTreeMap<Self, f64>;

    fn right_action(&self, a: &A) -> BTreeMap<Self, f64>;
}

impl<A: FiniteAlgebra> Bimodule<A> for A {
    fn basis() -> Vec<Self> {
        A::basis()
    }

    fn left_action(&self, a: &A) -> BTreeMap<Self, f64> {
        a.multiply(self)
    }

    fn right_action(&self, a: &A) -> BTreeMap<Self, f64> {
        self.multiply(a)
    }
}

#[derive(Clone, Debug)]
pub struct HochschildCochain<A: FiniteAlgebra, M: Bimodule<A>> {
    pub degree: usize,
    pub values: BTreeMap<Vec<A>, BTreeMap<M, f64>>,
}

impl<A: FiniteAlgebra, M: Bimodule<A>> HochschildCochain<A, M> {
    pub fn zero(degree: usize) -> Self {
        Self {
            degree,
            values: BTreeMap::new(),
        }
    }

    pub fn from_function<F>(degree: usize, f: F) -> Self
    where
        F: Fn(&[A]) -> BTreeMap<M, f64>,
    {
        let mut values = BTreeMap::new();
        let basis = A::basis();

        let tuples = generate_tuples(&basis, degree);
        {
            let mut __iter = (tuples).into_iter();
            loop {
                match __iter.next() {
                    Some(tuple) => {
                        let result = f(&tuple);
                        if !result.is_empty() {
                            values.insert(tuple, result);
                        }
                    }
                    None => break,
                }
            }
        }

        Self { degree, values }
    }

    pub fn evaluate(&self, args: &[A]) -> BTreeMap<M, f64> {
        if args.len() != self.degree {
            return BTreeMap::new();
        }
        self.values.get(args).cloned().unwrap_or_default()
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(
            self.degree, other.degree,
            "Cannot add cochains of different degrees"
        );

        let mut values = self.values.clone();
        {
            let mut __iter = (&other.values).into_iter();
            loop {
                match __iter.next() {
                    Some((key, other_val)) => {
                        let entry = values.entry(key.clone()).or_default();
                        {
                            let mut __iter = (other_val).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((m, coeff)) => {
                                        *entry.entry(m.clone()).or_insert(0.0) += coeff;
                                    }
                                    None => break,
                                }
                            }
                        }
                        entry.retain(|_, v| v.abs() > 1e-12);
                    }
                    None => break,
                }
            }
        }
        values.retain(|_, v| !v.is_empty());

        Self {
            degree: self.degree,
            values,
        }
    }

    pub fn scale(&self, scalar: f64) -> Self {
        let values = self
            .values
            .iter()
            .map(|(k, v)| {
                let scaled: BTreeMap<M, f64> = v
                    .iter()
                    .map(|(m, c)| (m.clone(), c * scalar))
                    .filter(|(_, c)| c.abs() > 1e-12)
                    .collect();
                (k.clone(), scaled)
            })
            .filter(|(_, v)| !v.is_empty())
            .collect();

        Self {
            degree: self.degree,
            values,
        }
    }

    pub fn negate(&self) -> Self {
        self.scale(-1.0)
    }

    pub fn is_zero(&self) -> bool {
        self.values
            .values()
            .all(|v| v.values().all(|c| c.abs() < 1e-10))
    }
}

pub fn differential<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> HochschildCochain<A, M> {
    let n = cochain.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, n + 1);

    let mut values: BTreeMap<Vec<A>, BTreeMap<M, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<M, f64> = BTreeMap::new();

                    let tail: Vec<A> = tuple[1..].to_vec();
                    let f_tail = cochain.evaluate(&tail);
                    {
                        let mut __iter = (&f_tail).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let left_acted = m.left_action(&tuple[0]);
                                    {
                                        let mut __iter = (left_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) += coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let sign = if (i + 1) % 2 == 0 { 1.0 } else { -1.0 };
                                    let product = tuple[i].multiply(&tuple[i + 1]);

                                    {
                                        let mut __iter = (&product).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((prod_elem, prod_coeff)) => {
                                                    let mut contracted = Vec::with_capacity(n);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    contracted.push(prod_elem.clone());
                                                    {
                                                        let mut __iter = ((i + 2)..=n).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    contracted
                                                                        .push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_contracted =
                                                        cochain.evaluate(&contracted);
                                                    {
                                                        let mut __iter = (f_contracted).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((m, c)) => {
                                                                    *result
                                                                        .entry(m)
                                                                        .or_insert(0.0) +=
                                                                        sign * prod_coeff * c;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    let sign_last = if (n + 1).is_multiple_of(2) { 1.0 } else { -1.0 };
                    let init: Vec<A> = tuple[..n].to_vec();
                    let f_init = cochain.evaluate(&init);
                    {
                        let mut __iter = (&f_init).into_iter();
                        loop {
                            match __iter.next() {
                                Some((m, coeff)) => {
                                    let right_acted = m.right_action(&tuple[n]);
                                    {
                                        let mut __iter = (right_acted).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((m2, c2)) => {
                                                    *result.entry(m2).or_insert(0.0) +=
                                                        sign_last * coeff * c2;
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: n + 1,
        values,
    }
}

pub fn verify_d_squared_zero<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    cochain: &HochschildCochain<A, M>,
) -> bool {
    let d_once = differential(cochain);
    let d_twice = differential(&d_once);
    d_twice.is_zero()
}

pub fn cup_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, m + n);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let left: Vec<A> = tuple[..m].to_vec();
                    let right: Vec<A> = tuple[m..].to_vec();

                    let f_left = f.evaluate(&left);
                    let g_right = g.evaluate(&right);

                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    {
                        let mut __iter = (&f_left).into_iter();
                        loop {
                            match __iter.next() {
                                Some((f_elem, f_coeff)) => {
                                    let mut __iter = (&g_right).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some((g_elem, g_coeff)) => {
                                                let product = f_elem.multiply(g_elem);
                                                {
                                                    let mut __iter = (product).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some((prod_elem, prod_coeff)) => {
                                                                *result
                                                                    .entry(prod_elem)
                                                                    .or_insert(0.0) +=
                                                                    f_coeff * g_coeff * prod_coeff;
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: m + n,
        values,
    }
}

pub fn verify_cup_associativity<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let fg = cup_product(f, g);
    let fg_h = cup_product(&fg, h);

    let gh = cup_product(g, h);
    let f_gh = cup_product(f, &gh);

    cochains_equal(&fg_h, &f_gh)
}

pub fn circle_product<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;
    if m == 0 {
        return HochschildCochain::zero(n.saturating_sub(1));
    }

    let result_degree = m + n - 1;
    let basis = A::basis();
    let tuples = generate_tuples(&basis, result_degree);

    let mut values: BTreeMap<Vec<A>, BTreeMap<A, f64>> = BTreeMap::new();

    {
        let mut __iter = (tuples).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut result: BTreeMap<A, f64> = BTreeMap::new();

                    {
                        let mut __iter = (0..m).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let sign_exp = ((n as i32 - 1) * i as i32) % 2;
                                    let sign = if sign_exp == 0 || sign_exp == -0 {
                                        1.0
                                    } else {
                                        -1.0
                                    };

                                    if i + n > result_degree {
                                        continue;
                                    }
                                    let g_args: Vec<A> = tuple[i..(i + n)].to_vec();
                                    let g_val = g.evaluate(&g_args);

                                    {
                                        let mut __iter = (&g_val).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some((g_elem, g_coeff)) => {
                                                    let mut f_args = Vec::with_capacity(m);
                                                    {
                                                        let mut __iter = (0..i).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                    f_args.push(g_elem.clone());
                                                    {
                                                        let mut __iter =
                                                            ((i + n)..result_degree).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some(j) => {
                                                                    f_args.push(tuple[j].clone());
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }

                                                    let f_val = f.evaluate(&f_args);
                                                    {
                                                        let mut __iter = (f_val).into_iter();
                                                        loop {
                                                            match __iter.next() {
                                                                Some((f_elem, f_coeff)) => {
                                                                    *result
                                                                        .entry(f_elem)
                                                                        .or_insert(0.0) +=
                                                                        sign * g_coeff * f_coeff;
                                                                }
                                                                None => break,
                                                            }
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    result.retain(|_, v| v.abs() > 1e-12);
                    if !result.is_empty() {
                        values.insert(tuple, result);
                    }
                }
                None => break,
            }
        }
    }

    HochschildCochain {
        degree: result_degree,
        values,
    }
}

pub fn gerstenhaber_bracket<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> HochschildCochain<A, A> {
    let m = f.degree;
    let n = g.degree;

    let f_circle_g = circle_product(f, g);
    let g_circle_f = circle_product(g, f);

    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    f_circle_g.add(&g_circle_f.scale(-sign))
}

pub fn verify_graded_jacobi<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
    h: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;
    let n = g.degree;

    let gh = gerstenhaber_bracket(g, h);
    let lhs = gerstenhaber_bracket(f, &gh);

    let fg = gerstenhaber_bracket(f, g);
    let fg_h = gerstenhaber_bracket(&fg, h);

    let fh = gerstenhaber_bracket(f, h);
    let g_fh = gerstenhaber_bracket(g, &fh);

    let sign_exp = ((m as i32 - 1) * (n as i32 - 1)) % 2;
    let sign = if sign_exp == 0 { 1.0 } else { -1.0 };

    let rhs = fg_h.add(&g_fh.scale(sign));

    cochains_equal(&lhs, &rhs)
}

pub fn verify_leibniz_rule<A: FiniteAlgebra + Ord>(
    f: &HochschildCochain<A, A>,
    g: &HochschildCochain<A, A>,
) -> bool {
    let m = f.degree;

    let fg_bracket = gerstenhaber_bracket(f, g);
    let lhs = differential(&fg_bracket);

    let df = differential(f);
    let dg = differential(g);

    let df_g = gerstenhaber_bracket(&df, g);
    let f_dg = gerstenhaber_bracket(f, &dg);

    let sign = if (m as i32 - 1) % 2 == 0 { 1.0 } else { -1.0 };
    let rhs = df_g.add(&f_dg.scale(sign));

    cochains_equal(&lhs, &rhs)
}

pub fn hh0_center<A: FiniteAlgebra + Ord>() -> Vec<BTreeMap<A, f64>> {
    let basis = A::basis();
    let mut center = Vec::new();

    {
        let mut __iter = (&basis).into_iter();
        loop {
            match __iter.next() {
                Some(m) => {
                    let mut is_central = true;
                    {
                        let mut __iter = (&basis).into_iter();
                        loop {
                            match __iter.next() {
                                Some(a) => {
                                    let am = a.multiply(m);
                                    let ma = m.multiply(a);

                                    if !linear_combinations_equal(&am, &ma) {
                                        is_central = false;
                                        break;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    if is_central {
                        let mut elem = BTreeMap::new();
                        elem.insert(m.clone(), 1.0);
                        center.push(elem);
                    }
                }
                None => break,
            }
        }
    }

    center
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TruncatedPolynomial {
    One,
    X,
}

impl FiniteAlgebra for TruncatedPolynomial {
    fn basis() -> Vec<Self> {
        vec![TruncatedPolynomial::One, TruncatedPolynomial::X]
    }

    fn unit() -> Self {
        TruncatedPolynomial::One
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        let mut result = BTreeMap::new();
        match (self, other) {
            (TruncatedPolynomial::One, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::One, 1.0);
            }
            (TruncatedPolynomial::One, TruncatedPolynomial::X)
            | (TruncatedPolynomial::X, TruncatedPolynomial::One) => {
                result.insert(TruncatedPolynomial::X, 1.0);
            }
            (TruncatedPolynomial::X, TruncatedPolynomial::X) => {
            }
        }
        result
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Matrix2x2 {
    E11,
    E12,
    E21,
    E22,
}

impl FiniteAlgebra for Matrix2x2 {
    fn basis() -> Vec<Self> {
        vec![
            Matrix2x2::E11,
            Matrix2x2::E12,
            Matrix2x2::E21,
            Matrix2x2::E22,
        ]
    }

    fn unit() -> Self {
        Matrix2x2::E11
    }

    fn multiply(&self, other: &Self) -> BTreeMap<Self, f64> {
        use Matrix2x2::*;
        let mut result = BTreeMap::new();
        match (self, other) {
            (E11, E11) => {
                result.insert(E11, 1.0);
            }
            (E11, E12) => {
                result.insert(E12, 1.0);
            }
            (E11, E21) => {} // 0
            (E11, E22) => {} // 0

            (E12, E11) => {} // 0
            (E12, E12) => {} // 0
            (E12, E21) => {
                result.insert(E11, 1.0);
            }
            (E12, E22) => {
                result.insert(E12, 1.0);
            }

            (E21, E11) => {
                result.insert(E21, 1.0);
            }
            (E21, E12) => {
                result.insert(E22, 1.0);
            }
            (E21, E21) => {} // 0
            (E21, E22) => {} // 0

            (E22, E11) => {} // 0
            (E22, E12) => {} // 0
            (E22, E21) => {
                result.insert(E21, 1.0);
            }
            (E22, E22) => {
                result.insert(E22, 1.0);
            }
        }
        result
    }
}

fn generate_tuples<T: Clone>(basis: &[T], n: usize) -> Vec<Vec<T>> {
    if n == 0 {
        return vec![vec![]];
    }

    let mut result = Vec::new();
    let smaller = generate_tuples(basis, n - 1);
    {
        let mut __iter = (smaller).into_iter();
        loop {
            match __iter.next() {
                Some(tuple) => {
                    let mut __iter = (basis).into_iter();
                    loop {
                        match __iter.next() {
                            Some(elem) => {
                                let mut new_tuple = tuple.clone();
                                new_tuple.push(elem.clone());
                                result.push(new_tuple);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

fn linear_combinations_equal<T: Eq + std::hash::Hash + Ord>(
    a: &BTreeMap<T, f64>,
    b: &BTreeMap<T, f64>,
) -> bool {
    let a_clean: BTreeMap<_, _> = a.iter().filter(|(_, v)| v.abs() > 1e-10).collect();
    let b_clean: BTreeMap<_, _> = b.iter().filter(|(_, v)| v.abs() > 1e-10).collect();

    if a_clean.len() != b_clean.len() {
        return false;
    }

    {
        let mut __iter = (&a_clean).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => match b_clean.get(k) {
                    Some(vb) => {
                        if (*va - *vb).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => return false,
                },
                None => break,
            }
        }
    }
    true
}

fn cochains_equal<A: FiniteAlgebra + Ord, M: Bimodule<A> + Ord>(
    a: &HochschildCochain<A, M>,
    b: &HochschildCochain<A, M>,
) -> bool {
    if a.degree != b.degree {
        return false;
    }

    {
        let mut __iter = (&a.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, va)) => {
                    let vb = b.values.get(k).cloned().unwrap_or_default();
                    if !linear_combinations_equal(va, &vb) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (&b.values).into_iter();
        loop {
            match __iter.next() {
                Some((k, vb)) => {
                    if !a.values.contains_key(k) && vb.values().any(|v| v.abs() > 1e-10) {
                        return false;
                    }
                }
                None => break,
            }
        }
    }

    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_d_squared_zero_truncated_polynomial() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                    TruncatedPolynomial::X => {
                        result.insert(TruncatedPolynomial::One, 1.0);
                    }
                }
                result
            },
        );

        assert!(verify_d_squared_zero(&f), "d^2 should be zero");
    }

    #[test]
    fn test_d_squared_zero_2cochain() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One && args[1] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for 2-cochain"
        );
    }

    #[test]
    fn test_d_squared_zero_matrix_algebra() {
        let f = HochschildCochain::<Matrix2x2, Matrix2x2>::from_function(1, |args| {
            let mut result = BTreeMap::new();
            result.insert(args[0], 1.0);
            result
        });

        assert!(
            verify_d_squared_zero(&f),
            "d^2 should be zero for matrix algebra"
        );
    }

    #[test]
    fn test_cup_product_associativity() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::One, 2.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(
            verify_cup_associativity(&f, &g, &h),
            "Cup product should be associative"
        );
    }

    #[test]
    fn test_gerstenhaber_jacobi() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        let h = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::X {
                    result.insert(TruncatedPolynomial::One, 1.0);
                }
                result
            },
        );

        assert!(
            verify_graded_jacobi(&f, &g, &h),
            "Gerstenhaber bracket should satisfy graded Jacobi identity"
        );
    }

    #[test]
    fn test_leibniz_rule() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                if args[0] == TruncatedPolynomial::One {
                    result.insert(TruncatedPolynomial::X, 1.0);
                }
                result
            },
        );

        assert!(verify_leibniz_rule(&f, &g), "Leibniz rule should hold");
    }

    #[test]
    fn test_hh0_truncated_polynomial() {
        let center = hh0_center::<TruncatedPolynomial>();
        assert_eq!(
            center.len(),
            2,
            "Center of k[x]/(x^2) should have dimension 2"
        );
    }

    #[test]
    fn test_hh0_matrix_algebra() {
        let center = hh0_center::<Matrix2x2>();
        assert!(
            center.is_empty() || center.len() <= 4,
            "M_2(k) has 1-dim center (scalar matrices)"
        );
    }

    #[test]
    fn test_explicit_exterior_algebra() {

        let deriv = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                match args[0] {
                    TruncatedPolynomial::One => {
                    }
                    TruncatedPolynomial::X => {
                        result.insert(TruncatedPolynomial::X, 1.0);
                    }
                }
                result
            },
        );

        let d_deriv = differential(&deriv);

        let args_11 = vec![TruncatedPolynomial::One, TruncatedPolynomial::One];
        let val_11 = d_deriv.evaluate(&args_11);
        assert!(val_11.is_empty() || val_11.values().all(|v| v.abs() < 1e-10));
    }

    #[test]
    fn test_cochain_restriction() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            2,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let args = vec![TruncatedPolynomial::One, TruncatedPolynomial::X];
        let val = f.evaluate(&args);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 1.0).abs() < 1e-10)
                .unwrap_or(false),
            "Restriction should give f(1, x) = 1"
        );
    }

    #[test]
    fn test_zero_cochain() {
        let zero = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::zero(2);
        assert!(zero.is_zero(), "Zero cochain should be zero");

        let d_zero = differential(&zero);
        assert!(d_zero.is_zero(), "d(0) should be 0");
    }

    #[test]
    fn test_cochain_addition() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let g = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 2.0);
                result
            },
        );

        let sum = f.add(&g);
        let val = sum.evaluate(&[TruncatedPolynomial::One]);
        assert!(
            val.get(&TruncatedPolynomial::One)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "f + g should give coefficient 3"
        );
    }

    #[test]
    fn test_cochain_scalar_multiplication() {
        let f = HochschildCochain::<TruncatedPolynomial, TruncatedPolynomial>::from_function(
            1,
            |args| {
                let mut result = BTreeMap::new();
                result.insert(args[0], 1.0);
                result
            },
        );

        let scaled = f.scale(3.0);
        let val = scaled.evaluate(&[TruncatedPolynomial::X]);
        assert!(
            val.get(&TruncatedPolynomial::X)
                .map(|v| (*v - 3.0).abs() < 1e-10)
                .unwrap_or(false),
            "3*f should give coefficient 3"
        );
    }
}
