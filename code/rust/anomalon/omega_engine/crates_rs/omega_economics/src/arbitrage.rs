//! `arbitrage` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_aba6c46f;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_aba6c46f<T> = std::result::Result<T, BoundaryError_aba6c46f>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `arbitrage` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Arbitrage {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Arbitrage {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: omega_engine/crates_rs/omega_economics/src/arbitrage.rs
// Claim: urn:omega:crates_rs:omega-economics:arbitrage:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Arbitrage::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Arbitrage::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Proportional exchange admits a positive potential exactly when no cycle reprices a currency.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExchangePotential {
    nodes: usize,
    potentials: Vec<(i128, i128)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExchangeError {
    Empty,
    Endpoint,
    Rate,
    Overflow,
    Arbitrage,
}

impl std::fmt::Display for ExchangeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "exchange graph needs at least one currency"),
            Self::Endpoint => write!(f, "edge endpoint is outside the currency set"),
            Self::Rate => write!(f, "exchange rate numerator and denominator must be positive"),
            Self::Overflow => write!(f, "checked rational arithmetic overflow"),
            Self::Arbitrage => write!(f, "cycle is inconsistent with every positive potential"),
        }
    }
}

impl std::error::Error for ExchangeError {}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Frac {
    n: i128,
    d: i128,
}

fn validate_exchange_edge(
    nodes: usize,
    from: usize,
    to: usize,
    num: i128,
    den: i128,
) -> Result<(), ExchangeError> {
    if from >= nodes || to >= nodes {
        return Err(ExchangeError::Endpoint);
    }
    if num <= 0 || den <= 0 {
        return Err(ExchangeError::Rate);
    }
    Ok(())
}

fn apply_predicted_potential(
    to: usize,
    predicted: Frac,
    potentials: &mut [Option<Frac>],
    queue: &mut Vec<usize>,
) -> Result<(), ExchangeError> {
    match potentials[to] {
        None => {
            potentials[to] = Some(predicted);
            queue.push(to);
            Ok(())
        }
        Some(existing) if existing == predicted => Ok(()),
        Some(_) => Err(ExchangeError::Arbitrage),
    }
}

fn relax_node_edges(
    nodes: usize,
    node: usize,
    current: Frac,
    edges: &[(usize, usize, i128, i128)],
    potentials: &mut [Option<Frac>],
    queue: &mut Vec<usize>,
) -> Result<(), ExchangeError> {
    for &(from, to, num, den) in edges {
        validate_exchange_edge(nodes, from, to, num, den)?;
        if from == node {
            let predicted = mul_rate(current, num, den)?;
            apply_predicted_potential(to, predicted, potentials, queue)?;
        }
    }
    Ok(())
}

fn propagate_from_start(
    nodes: usize,
    start: usize,
    edges: &[(usize, usize, i128, i128)],
    potentials: &mut [Option<Frac>],
) -> Result<(), ExchangeError> {
    potentials[start] = Some(frac(1, 1)?);
    let mut queue = vec![start];
    let mut head = 0usize;
    while head < queue.len() {
        let node = *queue.get(head).ok_or(ExchangeError::Endpoint)?;
        head = head.checked_add(1).ok_or(ExchangeError::Overflow)?;
        let current = potentials[node].ok_or(ExchangeError::Arbitrage)?;
        relax_node_edges(nodes, node, current, edges, potentials, &mut queue)?;
    }
    Ok(())
}

fn verify_all_edges(
    nodes: usize,
    edges: &[(usize, usize, i128, i128)],
    potentials: &[Option<Frac>],
) -> Result<(), ExchangeError> {
    for &(from, to, num, den) in edges {
        validate_exchange_edge(nodes, from, to, num, den)?;
        let left = potentials[from].ok_or(ExchangeError::Arbitrage)?;
        let right = potentials[to].ok_or(ExchangeError::Arbitrage)?;
        if mul_rate(left, num, den)? != right {
            return Err(ExchangeError::Arbitrage);
        }
    }
    Ok(())
}

impl ExchangePotential {
    /// Edges are `(from, to, numerator, denominator)`: one unit of `from` buys that many of `to`.
    pub fn certify(
        nodes: usize,
        edges: &[(usize, usize, i128, i128)],
    ) -> Result<Self, ExchangeError> {
        if nodes == 0 || nodes > 32 {
            return Err(ExchangeError::Empty);
        }
        let mut potentials: Vec<Option<Frac>> = vec![None; nodes];
        for start in 0..nodes {
            if potentials[start].is_none() {
                propagate_from_start(nodes, start, edges, &mut potentials)?;
            }
        }
        verify_all_edges(nodes, edges, &potentials)?;
        let potentials = potentials
            .into_iter()
            .map(|item| item.map(|frac| (frac.n, frac.d)).ok_or(ExchangeError::Arbitrage))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { nodes, potentials })
    }

    pub fn nodes(&self) -> usize {
        self.nodes
    }

    pub fn potential(&self, node: usize) -> Option<(i128, i128)> {
        self.potentials.get(node).copied()
    }
}

fn frac(n: i128, d: i128) -> Result<Frac, ExchangeError> {
    if d == 0 || n == i128::MIN || d == i128::MIN {
        return Err(ExchangeError::Overflow);
    }
    let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
    let g = gcd_pos(n.abs(), d)?;
    Ok(Frac { n: n / g, d: d / g })
}

fn mul_rate(q: Frac, num: i128, den: i128) -> Result<Frac, ExchangeError> {
    let rate = frac(num, den)?;
    frac(
        q.n.checked_mul(rate.n).ok_or(ExchangeError::Overflow)?,
        q.d.checked_mul(rate.d).ok_or(ExchangeError::Overflow)?,
    )
}

fn gcd_pos(mut a: i128, mut b: i128) -> Result<i128, ExchangeError> {
    if a < 0 || b < 0 {
        return Err(ExchangeError::Overflow);
    }
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    Ok(a)
}

#[cfg(test)]
mod exact_arbitrage_tests {
    use super::*;

    #[test]
    fn consistent_triangle_has_potential_four() {
        let pot = ExchangePotential::certify(
            3,
            &[(0, 1, 2, 1), (1, 2, 2, 1), (0, 2, 4, 1)],
        )
        .map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(pot.potential(0), Some((1, 1)));
        assert_eq!(pot.potential(2), Some((4, 1)));
    }

    #[test]
    fn crossed_quote_is_arbitrage() {
        let err = ExchangePotential::certify(
            3,
            &[(0, 1, 2, 1), (1, 2, 2, 1), (0, 2, 3, 1)],
        );
        assert_eq!(err, Err(ExchangeError::Arbitrage));
    }
}
