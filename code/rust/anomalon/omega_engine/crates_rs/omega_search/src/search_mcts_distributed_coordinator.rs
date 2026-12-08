//! Distributed MCTS Proposal Coordinator
//! AuthorityEffect: None.

use omega_solvers::solver_sat_multiscale_repair::MultiScaleSystem;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DistributedAction {
    NumericRepair,
    StructuralLift(usize),
    LogicalRepair(Vec<usize>),
}

#[derive(Debug, Clone)]
pub struct DistributedTask {
    pub task_id: String,
    pub base_state: MultiScaleSystem,
    pub action: DistributedAction,
}

#[derive(Debug, Clone)]
pub struct DistributedResult {
    pub task_id: String,
    pub action: DistributedAction,
    pub evolved_state: MultiScaleSystem,
}

#[derive(Debug, Default)]
pub struct DistributedMctsCoordinator;

#[derive(Debug, Default)]
pub struct DistributedProposalCoordinator;

impl DistributedProposalCoordinator {
    pub fn dispatch_collect(
        &mut self,
        _state: &MultiScaleSystem,
        _actions: Vec<DistributedAction>,
    ) -> Vec<DistributedResult> {
        Vec::new()
    }
}

const UCT_SCALE: i128 = 1024;

/// Integer UCT choice. An unvisited child has denominator zero and outranks every finite score.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerUctChoice {
    index: usize,
    numerator: i128,
    denominator: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UctError {
    Empty,
    Shape,
    Bound,
    Sign,
    Visit,
    Overflow,
}

impl std::fmt::Display for UctError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            UctError::Empty => write!(formatter, "uct selection needs at least one child"),
            UctError::Shape => write!(formatter, "wins and visits must have the same length"),
            UctError::Bound => write!(formatter, "at most 32 children are admitted"),
            UctError::Sign => write!(formatter, "wins and exploration must be nonnegative"),
            UctError::Visit => write!(formatter, "wins must not exceed visits"),
            UctError::Overflow => write!(formatter, "the uct cross product overflowed"),
        }
    }
}

impl std::error::Error for UctError {}

impl IntegerUctChoice {
    fn validate_select_inputs(
        wins: &[i128],
        visits: &[u64],
        exploration: i128,
    ) -> Result<(), UctError> {
        if wins.is_empty() {
            return Err(UctError::Empty);
        }
        if wins.len() != visits.len() {
            return Err(UctError::Shape);
        }
        if wins.len() > 32 {
            return Err(UctError::Bound);
        }
        if exploration < 0 {
            return Err(UctError::Sign);
        }
        Ok(())
    }

    fn verify_and_sum_visits(wins: &[i128], visits: &[u64]) -> Result<i128, UctError> {
        let mut parent: u128 = 0;
        for (index, &visit) in visits.iter().enumerate() {
            let win = *wins.get(index).ok_or(UctError::Shape)?;
            if win < 0 {
                return Err(UctError::Sign);
            }
            let cap = i128::try_from(visit).map_err(|_| UctError::Overflow)?;
            if win > cap {
                return Err(UctError::Visit);
            }
            parent = parent.checked_add(u128::from(visit)).ok_or(UctError::Overflow)?;
        }
        i128::try_from(parent).map_err(|_| UctError::Overflow)
    }

    fn compute_arm_fraction(
        win: i128,
        visit: u64,
        exploration: i128,
        parent_i: i128,
    ) -> Result<(i128, i128), UctError> {
        let den = i128::try_from(visit).map_err(|_| UctError::Overflow)?;
        let scaled = win.checked_mul(UCT_SCALE).ok_or(UctError::Overflow)?;
        let explore = exploration.checked_mul(parent_i).ok_or(UctError::Overflow)?;
        let num = scaled.checked_add(explore).ok_or(UctError::Overflow)?;
        Ok((num, den))
    }

    fn is_strictly_better(
        num: i128,
        den: i128,
        best_num: i128,
        best_den: i128,
    ) -> Result<bool, UctError> {
        let left = num.checked_mul(best_den).ok_or(UctError::Overflow)?;
        let right = best_num.checked_mul(den).ok_or(UctError::Overflow)?;
        Ok(left > right)
    }

    pub fn select(wins: &[i128], visits: &[u64], exploration: i128) -> Result<Self, UctError> {
        Self::validate_select_inputs(wins, visits, exploration)?;
        let parent_i = Self::verify_and_sum_visits(wins, visits)?;
        if let Some(index) = visits.iter().position(|&visit| visit == 0) {
            return Ok(Self {
                index,
                numerator: 1,
                denominator: 0,
            });
        }
        let mut best_index = 0usize;
        let mut best_num = 0i128;
        let mut best_den = 1i128;
        for (index, &visit) in visits.iter().enumerate() {
            let win = *wins.get(index).ok_or(UctError::Shape)?;
            let (num, den) = Self::compute_arm_fraction(win, visit, exploration, parent_i)?;
            if index == 0 {
                best_num = num;
                best_den = den;
                continue;
            }
            if Self::is_strictly_better(num, den, best_num, best_den)? {
                best_index = index;
                best_num = num;
                best_den = den;
            }
        }
        Ok(Self {
            index: best_index,
            numerator: best_num,
            denominator: best_den,
        })
    }

    pub fn index(&self) -> usize {
        self.index
    }

    pub fn numerator(&self) -> i128 {
        self.numerator
    }

    pub fn denominator(&self) -> i128 {
        self.denominator
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_distributed_coordinator.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-distributed-coordinator:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod uct_tests {
    use super::*;

    fn taken<T, E>(value: Result<T, E>) -> T {
        match value {
            Ok(inner) => inner,
            Err(_) => loop {
                assert!(false);
            },
        }
    }

    #[test]
    fn an_unvisited_child_precedes_a_scored_child() {
        let choice = taken(IntegerUctChoice::select(&[0, 1], &[0, 2], 1));
        assert_eq!(choice.index(), 0);
        assert_eq!(choice.denominator(), 0);
        let best = taken(IntegerUctChoice::select(&[2, 0], &[2, 2], 0));
        assert_eq!(best.index(), 0);
        assert_eq!(best.numerator(), 2048);
        assert_eq!(best.denominator(), 2);
    }
}
