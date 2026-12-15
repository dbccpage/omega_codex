// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__grpthry.rs bytes=7650 sha256=eb8b01acb34e540fb1bd0e33aca2eec7a43fbd7457f030a048a879f888731741
// Lambda 31: grpthry

pub fn instantiate() {
    // Implementation mapped to UROS primitives
}

// Migrated from advanced_mathematics.rs
use pyo3::prelude::*;

#[pyclass]
pub struct HardenedAdvancedMathResult {
    #[pyo3(get)]
    pub is_success: bool,
    #[pyo3(get)]
    pub value: Option<f64>,
    #[pyo3(get)]
    pub error: Option<String>,
}
// ---------------------------------------------------------------------------
// 1. Group Structure
// ---------------------------------------------------------------------------

pub trait Group: Sized + Clone {
    fn id() -> Self;
    fn op(self, other: Self) -> Self;
    fn inv(self) -> Self;
}

impl Group for i32 {
    #[inline]
    fn id() -> Self {
        0
    }
    #[inline]
    fn op(self, other: Self) -> Self {
        self + other
    }
    #[inline]
    fn inv(self) -> Self {
        -self
    }
}

impl Group for i64 {
    #[inline]
    fn id() -> Self {
        0
    }
    #[inline]
    fn op(self, other: Self) -> Self {
        self + other
    }
    #[inline]
    fn inv(self) -> Self {
        -self
    }
}

// ---------------------------------------------------------------------------
// 2. Free Group Structure
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Pos,
    Neg,
}

impl Sign {
    #[inline]
    pub fn flip(self) -> Self {
        match self {
            Sign::Pos => Sign::Neg,
            Sign::Neg => Sign::Pos,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Letter<A> {
    pub gen: A,
    pub sign: Sign,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreeGroup<A> {
    word: Vec<Letter<A>>,
}

impl<A: Clone + Eq> FreeGroup<A> {
    #[inline]
    pub fn empty() -> Self {
        Self { word: Vec::new() }
    }
    #[inline]
    pub fn of_gen(a: A) -> Self {
        Self {
            word: vec![Letter {
                gen: a,
                sign: Sign::Pos,
            }],
        }
    }

    pub fn inv(mut self) -> Self {
        self.word.reverse();
        for l in &mut self.word {
            l.sign = l.sign.flip();
        }
        self
    }

    pub fn mul(self, other: Self) -> Self {
        let mut out: Vec<Letter<A>> = Vec::with_capacity(self.word.len() + other.word.len());
        for l in self.word.into_iter().chain(other.word) {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        Self { word: out }
    }

    pub fn map<B: Clone + Eq, F: FnMut(A) -> B>(self, mut f: F) -> FreeGroup<B> {
        let mapped = self.word.into_iter().map(|l| Letter {
            gen: f(l.gen),
            sign: l.sign,
        });
        let mut out: Vec<Letter<B>> = Vec::new();
        for l in mapped {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        FreeGroup { word: out }
    }

    pub fn bind<B: Clone + Eq, K>(self, mut k: K) -> FreeGroup<B>
    where
        K: FnMut(A) -> FreeGroup<B>,
    {
        let mut acc = FreeGroup::<B>::empty();
        for l in self.word {
            let w = match l.sign {
                Sign::Pos => k(l.gen.clone()),
                Sign::Neg => k(l.gen).inv(),
            };
            acc = acc.mul(w);
        }
        acc
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.word.is_empty()
    }

    /// The length of the reduced word, acts as a proxy for topological complexity
    /// (e.g., winding number or minimal path length on the architecture reasoning graph).
    #[inline]
    pub fn word_length(&self) -> usize {
        self.word.len()
    }

    /// Checks if the word is fully reduced (no adjacent inverse character pairs).
    /// Used by topological analyzers to determine if an architecture loop is simplified.
    pub fn is_reduced(&self) -> bool {
        if self.word.len() < 2 {
            return true;
        }
        for i in 0..self.word.len() - 1 {
            let curr = &self.word[i];
            let next = &self.word[i + 1];
            if curr.gen == next.gen && curr.sign != next.sign {
                return false;
            }
        }
        true
    }

    pub fn eval<G, Phi>(&self, mut phi: Phi) -> G
    where
        G: Group,
        Phi: FnMut(&A) -> G,
    {
        let mut acc = G::id();
        for l in &self.word {
            let base = phi(&l.gen);
            let elt = match l.sign {
                Sign::Pos => base,
                Sign::Neg => base.inv(),
            };
            acc = acc.op(elt);
        }
        acc
    }

    #[cfg(test)]
    pub fn as_letters(&self) -> Vec<Letter<A>> {
        self.word.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_group_laws<G: Group + PartialEq + std::fmt::Debug>(a: G, b: G, c: G) {
        assert_eq!(G::id().op(a.clone()), a.clone(), "Left identity failed");
        assert_eq!(a.clone().op(G::id()), a.clone(), "Right identity failed");
        assert_eq!(
            a.clone().op(a.clone().inv()),
            G::id(),
            "Right inverse failed"
        );
        assert_eq!(
            a.clone().inv().op(a.clone()),
            G::id(),
            "Left inverse failed"
        );
        let left = a.clone().op(b.clone()).op(c.clone());
        let right = a.clone().op(b.clone().op(c.clone()));
        assert_eq!(left, right, "Associativity failed");
    }

    #[test]
    fn test_i32_group_laws() {
        check_group_laws::<i32>(3, -7, 12);
        check_group_laws::<i32>(0, 0, 0);
        check_group_laws::<i32>(-1, 1, -1);
    }

    #[test]
    fn test_i64_group_laws() {
        check_group_laws::<i64>(100, -200, 300);
        check_group_laws::<i64>(0, 0, 0);
        check_group_laws::<i64>(i64::MAX / 3, i64::MIN / 3, 42);
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct StringGroup(String);

    impl Group for StringGroup {
        fn id() -> Self {
            StringGroup("".to_string())
        }
        fn op(self, other: Self) -> Self {
            StringGroup(format!("{}{}", self.0, other.0))
        }
        fn inv(self) -> Self {
            StringGroup(self.0.chars().rev().collect())
        }
    }

    #[test]
    fn test_free_group_reduction_identity() {
        let a = FreeGroup::of_gen(1);
        let a_inv = a.clone().inv();
        let reduced = a.mul(a_inv);
        assert!(reduced.is_empty(), "a * a^-1 must reduce to empty word");
    }
}

/// Λ031: Group Theory
/// Goal: Finite groups, representations, Sylow theorems.
#[allow(dead_code)]
#[pyfunction]
fn lambda_031_grpthry(order: i64, prime: i64) -> HardenedAdvancedMathResult {
    if order <= 0 || prime <= 1 {
        return HardenedAdvancedMathResult {
            is_success: false,
            value: None,
            error: Some("Invalid order or prime".into()),
        };
    }
    let mut count = 0;
    let mut o = order;
    while o % prime == 0 {
        count += 1;
        o /= prime;
    }
    HardenedAdvancedMathResult {
        is_success: true,
        value: Some(count as f64),
        error: None,
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__grpthry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__grpthry.rs bytes=6728 sha256=33bb0a03f25c44bf6eb592b6108e0b50b1f32bf1d64a3bbf2ed92ae047cb0348

pub fn instantiate() {
}

use pyo3::prelude::*;

#[pyclass]
pub struct HardenedAdvancedMathResult {
    #[pyo3(get)]
    pub is_success: bool,
    #[pyo3(get)]
    pub value: Option<f64>,
    #[pyo3(get)]
    pub error: Option<String>,
}

pub trait Group: Sized + Clone {
    fn id() -> Self;
    fn op(self, other: Self) -> Self;
    fn inv(self) -> Self;
}

impl Group for i32 {
    #[inline]
    fn id() -> Self {
        0
    }
    #[inline]
    fn op(self, other: Self) -> Self {
        self + other
    }
    #[inline]
    fn inv(self) -> Self {
        -self
    }
}

impl Group for i64 {
    #[inline]
    fn id() -> Self {
        0
    }
    #[inline]
    fn op(self, other: Self) -> Self {
        self + other
    }
    #[inline]
    fn inv(self) -> Self {
        -self
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Pos,
    Neg,
}

impl Sign {
    #[inline]
    pub fn flip(self) -> Self {
        match self {
            Sign::Pos => Sign::Neg,
            Sign::Neg => Sign::Pos,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Letter<A> {
    pub gen: A,
    pub sign: Sign,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreeGroup<A> {
    word: Vec<Letter<A>>,
}

impl<A: Clone + Eq> FreeGroup<A> {
    #[inline]
    pub fn empty() -> Self {
        Self { word: Vec::new() }
    }
    #[inline]
    pub fn of_gen(a: A) -> Self {
        Self {
            word: vec![Letter {
                gen: a,
                sign: Sign::Pos,
            }],
        }
    }

    pub fn inv(mut self) -> Self {
        self.word.reverse();
        for l in &mut self.word {
            l.sign = l.sign.flip();
        }
        self
    }

    pub fn mul(self, other: Self) -> Self {
        let mut out: Vec<Letter<A>> = Vec::with_capacity(self.word.len() + other.word.len());
        for l in self.word.into_iter().chain(other.word) {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        Self { word: out }
    }

    pub fn map<B: Clone + Eq, F: FnMut(A) -> B>(self, mut f: F) -> FreeGroup<B> {
        let mapped = self.word.into_iter().map(|l| Letter {
            gen: f(l.gen),
            sign: l.sign,
        });
        let mut out: Vec<Letter<B>> = Vec::new();
        for l in mapped {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        FreeGroup { word: out }
    }

    pub fn bind<B: Clone + Eq, K>(self, mut k: K) -> FreeGroup<B>
    where
        K: FnMut(A) -> FreeGroup<B>,
    {
        let mut acc = FreeGroup::<B>::empty();
        for l in self.word {
            let w = match l.sign {
                Sign::Pos => k(l.gen.clone()),
                Sign::Neg => k(l.gen).inv(),
            };
            acc = acc.mul(w);
        }
        acc
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.word.is_empty()
    }

    #[inline]
    pub fn word_length(&self) -> usize {
        self.word.len()
    }

    pub fn is_reduced(&self) -> bool {
        if self.word.len() < 2 {
            return true;
        }
        for i in 0..self.word.len() - 1 {
            let curr = &self.word[i];
            let next = &self.word[i + 1];
            if curr.gen == next.gen && curr.sign != next.sign {
                return false;
            }
        }
        true
    }

    pub fn eval<G, Phi>(&self, mut phi: Phi) -> G
    where
        G: Group,
        Phi: FnMut(&A) -> G,
    {
        let mut acc = G::id();
        for l in &self.word {
            let base = phi(&l.gen);
            let elt = match l.sign {
                Sign::Pos => base,
                Sign::Neg => base.inv(),
            };
            acc = acc.op(elt);
        }
        acc
    }

    #[cfg(test)]
    pub fn as_letters(&self) -> Vec<Letter<A>> {
        self.word.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_group_laws<G: Group + PartialEq + std::fmt::Debug>(a: G, b: G, c: G) {
        assert_eq!(G::id().op(a.clone()), a.clone(), "Left identity failed");
        assert_eq!(a.clone().op(G::id()), a.clone(), "Right identity failed");
        assert_eq!(
            a.clone().op(a.clone().inv()),
            G::id(),
            "Right inverse failed"
        );
        assert_eq!(
            a.clone().inv().op(a.clone()),
            G::id(),
            "Left inverse failed"
        );
        let left = a.clone().op(b.clone()).op(c.clone());
        let right = a.clone().op(b.clone().op(c.clone()));
        assert_eq!(left, right, "Associativity failed");
    }

    #[test]
    fn test_i32_group_laws() {
        check_group_laws::<i32>(3, -7, 12);
        check_group_laws::<i32>(0, 0, 0);
        check_group_laws::<i32>(-1, 1, -1);
    }

    #[test]
    fn test_i64_group_laws() {
        check_group_laws::<i64>(100, -200, 300);
        check_group_laws::<i64>(0, 0, 0);
        check_group_laws::<i64>(i64::MAX / 3, i64::MIN / 3, 42);
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct StringGroup(String);

    impl Group for StringGroup {
        fn id() -> Self {
            StringGroup("".to_string())
        }
        fn op(self, other: Self) -> Self {
            StringGroup(format!("{}{}", self.0, other.0))
        }
        fn inv(self) -> Self {
            StringGroup(self.0.chars().rev().collect())
        }
    }

    #[test]
    fn test_free_group_reduction_identity() {
        let a = FreeGroup::of_gen(1);
        let a_inv = a.clone().inv();
        let reduced = a.mul(a_inv);
        assert!(reduced.is_empty(), "a * a^-1 must reduce to empty word");
    }
}

#[allow(dead_code)]
#[pyfunction]
fn lambda_031_grpthry(order: i64, prime: i64) -> HardenedAdvancedMathResult {
    if order <= 0 || prime <= 1 {
        return HardenedAdvancedMathResult {
            is_success: false,
            value: None,
            error: Some("Invalid order or prime".into()),
        };
    }
    let mut count = 0;
    let mut o = order;
    while o % prime == 0 {
        count += 1;
        o /= prime;
    }
    HardenedAdvancedMathResult {
        is_success: true,
        value: Some(count as f64),
        error: None,
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__grpthry.rs
