
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TLBasis {
    pub n: usize,
    pub pairs: Vec<(usize, usize)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TLElement {
    pub n: usize,
    pub terms: HashMap<Vec<(usize, usize)>, f64>,
}

impl TLElement {
    pub fn zero(n: usize) -> Self {
        Self {
            n,
            terms: HashMap::new(),
        }
    }

    pub fn from_basis(n: usize, pairs: Vec<(usize, usize)>) -> Self {
        let mut terms = HashMap::new();
        terms.insert(pairs, 1.0);
        Self { n, terms }
    }

    pub fn scale(&self, c: f64) -> Self {
        let mut result = self.clone();
        {
            let mut __iter = (result.terms.values_mut()).into_iter();
            loop {
                match __iter.next() {
                    Some(v) => {
                        *v *= c;
                    }
                    None => break,
                }
            }
        }
        result
    }

    pub fn add(&self, other: &TLElement) -> Self {
        let mut result = self.clone();
        {
            let mut __iter = (&other.terms).into_iter();
            loop {
                match __iter.next() {
                    Some((k, v)) => {
                        *result.terms.entry(k.clone()).or_insert(0.0) += v;
                    }
                    None => break,
                }
            }
        }
        result.terms.retain(|_, v| v.abs() > 1e-14);
        result
    }

    pub fn approx_eq(&self, other: &TLElement, tol: f64) -> bool {
        if self.n != other.n {
            return false;
        }
        let mut all_keys: std::collections::HashSet<_> = self.terms.keys().collect();
        all_keys.extend(other.terms.keys());
        {
            let mut __iter = (all_keys).into_iter();
            loop {
                match __iter.next() {
                    Some(k) => {
                        let a = self.terms.get(k).copied().unwrap_or(0.0);
                        let b = other.terms.get(k).copied().unwrap_or(0.0);
                        if (a - b).abs() > tol {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TemperleyLiebAlgebra {
    pub n: usize,
    pub delta: f64,
}

impl TemperleyLiebAlgebra {
    pub fn new(n: usize, delta: f64) -> Self {
        Self { n, delta }
    }

    pub fn identity(&self) -> TLElement {
        let pairs: Vec<(usize, usize)> = (0..self.n).map(|i| (i, self.n + i)).collect();
        TLElement::from_basis(self.n, pairs)
    }

    pub fn generator(&self, i: usize) -> TLElement {
        assert!(i >= 1 && i < self.n, "Generator index must be 1..n-1");
        let idx = i - 1; // 0-indexed

        let mut pairs = Vec::new();
        pairs.push((idx, idx + 1));
        pairs.push((self.n + idx, self.n + idx + 1));
        {
            let mut __iter = (0..self.n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        if j != idx && j != idx + 1 {
                            pairs.push((j, self.n + j));
                        }
                    }
                    None => break,
                }
            }
        }
        pairs.sort();
        TLElement::from_basis(self.n, pairs)
    }

    pub fn multiply(&self, a: &TLElement, b: &TLElement) -> TLElement {
        let mut result = TLElement::zero(self.n);

        {
            let mut __iter = (&a.terms).into_iter();
            loop {
                match __iter.next() {
                    Some((a_pairs, a_coeff)) => {
                        let mut __iter = (&b.terms).into_iter();
                        loop {
                            match __iter.next() {
                                Some((b_pairs, b_coeff)) => {
                                    let (prod_pairs, n_loops) =
                                        compose_diagrams(self.n, a_pairs, b_pairs);
                                    let coeff = a_coeff * b_coeff * self.delta.powi(n_loops as i32);
                                    let entry = result.terms.entry(prod_pairs).or_insert(0.0);
                                    *entry += coeff;
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        result.terms.retain(|_, v| v.abs() > 1e-14);
        result
    }

    pub fn catalan_dimension(&self) -> usize {
        catalan(self.n)
    }
}

fn compose_diagrams(
    n: usize,
    a_pairs: &[(usize, usize)],
    b_pairs: &[(usize, usize)],
) -> (Vec<(usize, usize)>, usize) {
    let total = 3 * n;
    let mut adj = vec![Vec::new(); total];

    {
        let mut __iter = (a_pairs).into_iter();
        loop {
            match __iter.next() {
                Some(&(i, j)) => {
                    adj[i].push(j);
                    adj[j].push(i);
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (b_pairs).into_iter();
        loop {
            match __iter.next() {
                Some(&(bi, bj)) => {
                    let ci = bi + n;
                    let cj = bj + n;
                    adj[ci].push(cj);
                    adj[cj].push(ci);
                }
                None => break,
            }
        }
    }

    let mut visited = vec![false; total];
    let mut result_pairs = Vec::new();
    let mut n_loops = 0usize;

    {
        let mut __iter = (0..total).into_iter();
        loop {
            match __iter.next() {
                Some(start) => {
                    if visited[start] {
                        continue;
                    }
                    if adj[start].len() == 1 {
                        let mut cur = start;
                        let mut end = start;
                        loop {
                            visited[cur] = true;
                            let next = adj[cur].iter().find(|&&n_idx| !visited[n_idx]);
                            if let Some(&nxt) = next {
                                cur = nxt;
                            } else {
                                end = cur;
                                break;
                            }
                        }

                        if start < end {
                            let mut p1 = start;
                            let mut p2 = end;
                            if p1 >= 2 * n {
                                p1 -= n;
                            }
                            if p2 >= 2 * n {
                                p2 -= n;
                            }
                            if p1 > p2 {
                                std::mem::swap(&mut p1, &mut p2);
                            }
                            result_pairs.push((p1, p2));
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (0..total).into_iter();
        loop {
            match __iter.next() {
                Some(start) => {
                    if visited[start] {
                        continue;
                    }
                    if adj[start].len() == 2 {
                        n_loops += 1;
                        let mut cur = start;
                        loop {
                            visited[cur] = true;
                            let next = adj[cur].iter().find(|&&n_idx| !visited[n_idx]);
                            if let Some(&nxt) = next {
                                cur = nxt;
                            } else {
                                break;
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    result_pairs.sort();
    (result_pairs, n_loops)
}

pub fn catalan(n: usize) -> usize {
    if n <= 1 {
        return 1;
    }
    let mut c = 1u128;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    c = c * (2 * n - i) as u128 / (i + 1) as u128;
                }
                None => break,
            }
        }
    }
    (c / (n + 1) as u128) as usize
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TLTear {
    IdempotentViolation { generator: usize },
    CommutativityViolation { i: usize, j: usize },
    JonesRelationViolation { i: usize },
    InvalidDelta,
    DimensionMismatch { expected: usize, got: usize },
}

pub struct TemperleyLiebValidator {
    pub algebra: TemperleyLiebAlgebra,
    pub tolerance: f64,
}

impl TemperleyLiebValidator {
    pub fn new(algebra: TemperleyLiebAlgebra) -> Self {
        Self {
            algebra,
            tolerance: 1e-10,
        }
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    pub fn validate_delta(&self) -> Result<(), TLTear> {
        if self.algebra.delta.is_nan()
            || self.algebra.delta.is_infinite()
            || self.algebra.delta.abs() < 1e-15
        {
            return Err(TLTear::InvalidDelta);
        }
        Ok(())
    }

    pub fn validate_idempotent(&self) -> Result<(), TLTear> {
        {
            let mut __iter = (1..self.algebra.n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let ei = self.algebra.generator(i);
                        let ei_sq = self.algebra.multiply(&ei, &ei);
                        let delta_ei = ei.scale(self.algebra.delta);

                        if !ei_sq.approx_eq(&delta_ei, self.tolerance) {
                            return Err(TLTear::IdempotentViolation { generator: i });
                        }
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }

    pub fn validate_far_commutativity(&self) -> Result<(), TLTear> {
        {
            let mut __iter = (1..self.algebra.n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 2)..self.algebra.n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let ei = self.algebra.generator(i);
                                    let ej = self.algebra.generator(j);
                                    let ij = self.algebra.multiply(&ei, &ej);
                                    let ji = self.algebra.multiply(&ej, &ei);
                                    if !ij.approx_eq(&ji, self.tolerance) {
                                        return Err(TLTear::CommutativityViolation { i, j });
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
        Ok(())
    }

    pub fn validate_jones_relation(&self) -> Result<(), TLTear> {
        {
            let mut __iter = (1..(self.algebra.n - 1)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let ei = self.algebra.generator(i);
                        let ei1 = self.algebra.generator(i + 1);

                        let ei_ei1 = self.algebra.multiply(&ei, &ei1);
                        let ei_ei1_ei = self.algebra.multiply(&ei_ei1, &ei);

                        if !ei_ei1_ei.approx_eq(&ei, self.tolerance) {
                            return Err(TLTear::JonesRelationViolation { i });
                        }
                    }
                    None => break,
                }
            }
        }
        Ok(())
    }

    pub fn validate_all(&self) -> Result<(), TLTear> {
        self.validate_delta()?;
        self.validate_idempotent()?;
        self.validate_far_commutativity()?;
        self.validate_jones_relation()?;
        Ok(())
    }
}

pub fn kauffman_bracket_unknot(q: f64) -> f64 {
    -(q * q + 1.0 / (q * q))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_catalan_numbers() {
        assert_eq!(catalan(0), 1);
        assert_eq!(catalan(1), 1);
        assert_eq!(catalan(2), 2);
        assert_eq!(catalan(3), 5);
        assert_eq!(catalan(4), 14);
        assert_eq!(catalan(5), 42);
    }

    #[test]
    fn test_tl2_idempotent() {
        let tl = TemperleyLiebAlgebra::new(2, 2.0);
        let v = TemperleyLiebValidator::new(tl);
        assert!(v.validate_idempotent().is_ok());
    }

    #[test]
    fn test_tl3_jones_relation() {
        let tl = TemperleyLiebAlgebra::new(3, 2.0);
        let v = TemperleyLiebValidator::new(tl);
        assert!(v.validate_jones_relation().is_ok());
    }

    #[test]
    fn test_tl4_far_commutativity() {
        let tl = TemperleyLiebAlgebra::new(4, 2.0);
        let v = TemperleyLiebValidator::new(tl);
        assert!(v.validate_far_commutativity().is_ok());
    }

    #[test]
    fn test_tl3_all_axioms() {
        let tl = TemperleyLiebAlgebra::new(3, 2.0);
        let v = TemperleyLiebValidator::new(tl);
        assert!(v.validate_all().is_ok());
    }

    #[test]
    fn test_invalid_delta_rejected() {
        let tl = TemperleyLiebAlgebra::new(3, 0.0);
        let v = TemperleyLiebValidator::new(tl);
        match v.validate_delta() {
            Err(TLTear::InvalidDelta) => {}
            other => panic!("Expected InvalidDelta, got {:?}", other),
        }
    }

    #[test]
    fn test_kauffman_bracket_unknot() {
        let bracket = kauffman_bracket_unknot(1.0);
        assert!((bracket + 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_identity_is_identity() {
        let tl = TemperleyLiebAlgebra::new(3, 2.0);
        let id = tl.identity();
        let e1 = tl.generator(1);
        let prod = tl.multiply(&id, &e1);
        assert!(prod.approx_eq(&e1, 1e-10), "id·e₁ should equal e₁");
    }

    #[test]
    fn test_tl_tear_serializable() {
        let tear = TLTear::JonesRelationViolation { i: 2 };
        let json = serde_json::to_string(&tear).unwrap();
        let restored: TLTear = serde_json::from_str(&json).unwrap();
        assert_eq!(restored, tear);
    }
}
