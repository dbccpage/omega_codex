use crate::{adaptive_queries::CorrectionWindow, BigInt};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};

/// A deterministic action on the current state. The answer accompanies the successor.
#[derive(Clone, Copy, Debug)]
pub struct Transition {
    pub successor: usize,
    pub answer: bool,
}

pub struct Intervention {
    pub cost: usize,
    /// A missing entry forbids this action in that state.
    pub transitions: Vec<Option<Transition>>,
}

/// All possible successors and answers for each current state.
/// An empty support forbids the action in that state.
pub struct SupportedIntervention {
    pub cost: usize,
    pub transitions: Vec<Vec<Transition>>,
}

#[derive(Clone)]
struct Action {
    cost: usize,
    transitions: Vec<[u16; 2]>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum InterventionPlan {
    Answer(BigInt),
    Act {
        action: usize,
        no: Option<Box<InterventionPlan>>,
        yes: Option<Box<InterventionPlan>>,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct InterventionSolution {
    pub cost: usize,
    pub plan: InterventionPlan,
}

#[derive(Debug, PartialEq, Eq)]
pub enum InterventionWindowPlan {
    MarginExhaustedAtStart,
    NoPlanWithinWindow {
        last_tick: usize,
    },
    Feasible {
        last_tick: usize,
        solution: InterventionSolution,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterventionWindowError {
    Planning(InterventionError),
    NegativeEnclosure,
}

/// Error growth while the action runs and optional certified bounds at completion.
/// Post-action bounds are indexed by the observed answer, false then true.
pub struct ActionEnclosure {
    pub growth: BigInt,
    pub after: [Option<BigInt>; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpdatedEnclosureError {
    Planning(InterventionError),
    ActionCount,
    NegativeBound,
}

/// A checked table of supplied enclosures for a fixed intervention model.
pub struct InterventionEnclosures<'m, 'a> {
    model: &'m InterventionModel<'a>,
    actions: &'m [ActionEnclosure],
    margin: &'m BigInt,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct EnclosureState {
    belief: u16,
    remaining_actions: usize,
    remaining_ticks: usize,
    error: BigInt,
}

impl<'m, 'a> InterventionEnclosures<'m, 'a> {
    pub fn new(
        model: &'m InterventionModel<'a>,
        actions: &'m [ActionEnclosure],
        margin: &'m BigInt,
    ) -> Result<Self, UpdatedEnclosureError> {
        if actions.len() != model.actions.len() {
            return Err(UpdatedEnclosureError::ActionCount);
        }
        if *margin < BigInt::ZERO
            || actions.iter().any(|action| {
                action.growth < BigInt::ZERO
                    || action
                        .after
                        .iter()
                        .flatten()
                        .any(|bound| *bound < BigInt::ZERO)
            })
        {
            return Err(UpdatedEnclosureError::NegativeBound);
        }
        Ok(Self {
            model,
            actions,
            margin,
        })
    }

    /// Find a valid tree under the declared initial bound, action limit and tick horizon.
    /// The first feasible tree is returned.
    pub fn solve(
        &self,
        initial: &[usize],
        initial_error: &BigInt,
        max_actions: usize,
        horizon: usize,
    ) -> Result<Option<InterventionSolution>, UpdatedEnclosureError> {
        let state = self.start(initial, initial_error, max_actions, horizon)?;
        Ok(self.search(state, &mut HashSet::new()))
    }

    /// Largest nonnegative initial error admitting a plan with these resources.
    /// None means even zero initial error is infeasible.
    pub fn maximum_initial_error(
        &self,
        initial: &[usize],
        max_actions: usize,
        horizon: usize,
    ) -> Result<Option<BigInt>, UpdatedEnclosureError> {
        let belief = self
            .model
            .bounded_belief(initial, max_actions)
            .map_err(UpdatedEnclosureError::Planning)?;
        let limit = self.error_limit(belief, max_actions, horizon, &mut HashMap::new());
        Ok((limit > BigInt::ZERO).then(|| limit - 1_u8))
    }

    /// Find a tree minimizing the worst elapsed ticks within the supplied budgets.
    /// None means no tree meets the given horizon and action limit.
    pub fn solve_earliest(
        &self,
        initial: &[usize],
        initial_error: &BigInt,
        max_actions: usize,
        horizon: usize,
    ) -> Result<Option<InterventionSolution>, UpdatedEnclosureError> {
        let mut state = self.start(initial, initial_error, max_actions, horizon)?;
        if &state.error >= self.margin {
            return Ok(None);
        }
        let mut cache = HashMap::new();
        let mut feasible = |deadline| {
            state.error < self.error_limit(state.belief, max_actions, deadline, &mut cache)
        };
        if !feasible(horizon) {
            return Ok(None);
        }
        let (mut lo, mut hi) = (0, horizon);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if feasible(mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        state.remaining_ticks = lo;
        Ok(self.search(state, &mut HashSet::new()))
    }

    /// Replay a tree at its declared cost and check that no earlier deadline is feasible.
    pub fn verify_earliest(
        &self,
        initial: &[usize],
        initial_error: &BigInt,
        max_actions: usize,
        solution: &InterventionSolution,
    ) -> Result<bool, UpdatedEnclosureError> {
        let state = self.start(initial, initial_error, max_actions, solution.cost)?;
        if self.replay(&state, &solution.plan) != Some(solution.cost) {
            return Ok(false);
        }
        Ok(solution.cost == 0
            || state.error
                >= self.error_limit(
                    state.belief,
                    max_actions,
                    solution.cost - 1,
                    &mut HashMap::new(),
                ))
    }

    // A limit L admits exactly the nonnegative errors strictly below L.
    fn error_limit(
        &self,
        belief: u16,
        remaining: usize,
        ticks: usize,
        cache: &mut HashMap<(u16, usize, usize), BigInt>,
    ) -> BigInt {
        if self.model.leaf_fits(belief) || *self.margin == BigInt::ZERO {
            return self.margin.clone();
        }
        if remaining == 0 {
            return BigInt::ZERO;
        }
        let key = (belief, remaining, ticks);
        if let Some(limit) = cache.get(&key) {
            return limit.clone();
        }
        let mut best = BigInt::ZERO;
        for (action, enclosure) in self.model.actions.iter().zip(self.actions) {
            let Some(after_ticks) = ticks.checked_sub(action.cost) else {
                continue;
            };
            let Some(children) = self.model.successors(belief, action) else {
                continue;
            };
            let growth = &enclosure.growth * action.cost;
            let mut limit = (self.margin - &growth).max(BigInt::ZERO);
            for (belief, reset) in children.into_iter().zip(&enclosure.after) {
                if limit <= best {
                    break;
                }
                if belief == 0 {
                    continue;
                }
                let child = self.error_limit(belief, remaining - 1, after_ticks, cache);
                match reset {
                    Some(bound) if bound >= &child => limit = BigInt::ZERO,
                    Some(_) => (),
                    None => limit = limit.min((child - &growth).max(BigInt::ZERO)),
                }
            }
            best = best.max(limit);
            if &best == self.margin {
                break;
            }
        }
        cache.insert(key, best.clone());
        best
    }

    /// Replay the plan's elapsed costs and each reachable action's enclosure.
    pub fn verify(
        &self,
        initial: &[usize],
        initial_error: &BigInt,
        max_actions: usize,
        horizon: usize,
        solution: &InterventionSolution,
    ) -> Result<bool, UpdatedEnclosureError> {
        let state = self.start(initial, initial_error, max_actions, horizon)?;
        Ok(self.replay(&state, &solution.plan) == Some(solution.cost))
    }

    fn start(
        &self,
        initial: &[usize],
        initial_error: &BigInt,
        max_actions: usize,
        horizon: usize,
    ) -> Result<EnclosureState, UpdatedEnclosureError> {
        let belief = self
            .model
            .bounded_belief(initial, max_actions)
            .map_err(UpdatedEnclosureError::Planning)?;
        if *initial_error < BigInt::ZERO {
            return Err(UpdatedEnclosureError::NegativeBound);
        }
        Ok(EnclosureState {
            belief,
            remaining_actions: max_actions,
            remaining_ticks: horizon,
            error: initial_error.clone(),
        })
    }

    fn advance(
        &self,
        state: &EnclosureState,
        index: usize,
    ) -> Option<(usize, [Option<EnclosureState>; 2])> {
        let action = self.model.actions.get(index)?;
        let remaining_actions = state.remaining_actions.checked_sub(1)?;
        let remaining_ticks = state.remaining_ticks.checked_sub(action.cost)?;
        let beliefs = self.model.successors(state.belief, action)?;
        let enclosure = &self.actions[index];
        let peak = &state.error + &enclosure.growth * action.cost;
        if &peak >= self.margin {
            return None;
        }
        let children = std::array::from_fn(|answer| {
            (beliefs[answer] != 0).then(|| EnclosureState {
                belief: beliefs[answer],
                remaining_actions,
                remaining_ticks,
                error: enclosure.after[answer].as_ref().unwrap_or(&peak).clone(),
            })
        });
        Some((action.cost, children))
    }

    fn search(
        &self,
        state: EnclosureState,
        failed: &mut HashSet<EnclosureState>,
    ) -> Option<InterventionSolution> {
        if &state.error >= self.margin || failed.contains(&state) {
            return None;
        }
        if self.model.leaf_fits(state.belief) {
            let (low, high) = self.model.extrema(state.belief);
            return Some(InterventionSolution {
                cost: 0,
                plan: InterventionPlan::Answer(low + high),
            });
        }
        for index in 0..self.actions.len() {
            let Some((cost, [no, yes])) = self.advance(&state, index) else {
                continue;
            };
            let mut planned = |child: Option<EnclosureState>| match child {
                Some(child) => self.search(child, failed).map(Some),
                None => Some(None),
            };
            if let (Some(no), Some(yes)) = (planned(no), planned(yes)) {
                let worst = no
                    .iter()
                    .chain(&yes)
                    .map(|child| child.cost)
                    .max()
                    .unwrap_or(0);
                return Some(InterventionSolution {
                    cost: cost + worst,
                    plan: InterventionPlan::Act {
                        action: index,
                        no: no.map(|child| Box::new(child.plan)),
                        yes: yes.map(|child| Box::new(child.plan)),
                    },
                });
            }
        }
        failed.insert(state);
        None
    }

    fn replay(&self, state: &EnclosureState, plan: &InterventionPlan) -> Option<usize> {
        if &state.error >= self.margin {
            return None;
        }
        match plan {
            InterventionPlan::Answer(_) => self.model.replay(state.belief, 0, plan),
            InterventionPlan::Act { action, no, yes } => {
                let (cost, children) = self.advance(state, *action)?;
                let worst =
                    children
                        .iter()
                        .zip([no, yes])
                        .try_fold(0, |worst, (child, tree)| match (child, tree) {
                            (None, None) => Some(worst),
                            (Some(child), Some(tree)) => {
                                self.replay(child, tree).map(|ticks| worst.max(ticks))
                            }
                            _ => None,
                        })?;
                cost.checked_add(worst)
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum UnboundedIntervention {
    /// A valid plan exists within this many actions, disregarding cost.
    Reachable {
        max_actions: usize,
    },
    Refused(InterventionRefusal),
}

/// A closed set of losing beliefs. Bit i denotes membership of state i.
#[derive(Debug, PartialEq, Eq)]
pub struct InterventionRefusal {
    pub beliefs: Vec<u16>,
}

/// A finite cost label and a choice that attains it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterventionCostLabel {
    pub cost: u128,
    pub rank: usize,
    pub action: Option<usize>,
}

/// Indexed by belief mask. An absent label certifies that the belief is losing.
#[derive(Debug, PartialEq, Eq)]
pub struct InterventionCostCertificate {
    pub beliefs: Vec<Option<InterventionCostLabel>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterventionError {
    InvalidModel,
    InvalidBelief,
    NegativeTolerance,
    HorizonLimit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbstractionError {
    StateMap,
    ActionCount,
    ActionCost {
        action: usize,
    },
    Forbidden {
        action: usize,
        state: usize,
    },
    MissingOutcome {
        action: usize,
        state: usize,
        answer: bool,
    },
    Tolerance {
        state: usize,
    },
}

/// A checked abstraction with shared action indices and binary answers.
pub struct InterventionAbstraction<'m, 'a, 'c> {
    concrete: &'m InterventionModel<'c>,
    abstract_model: &'m InterventionModel<'a>,
    project: &'m [usize],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotientError {
    Abstraction(AbstractionError),
    DifferentTolerance,
    DifferentCost {
        action: usize,
    },
    DifferentOutcomes {
        action: usize,
        state: usize,
        answer: bool,
    },
}

/// A state map that preserves the complete set of feasible budgets and horizons.
pub struct InterventionQuotient<'m, 'a, 'c>(InterventionAbstraction<'m, 'a, 'c>);

impl<'m, 'a, 'c> InterventionQuotient<'m, 'a, 'c> {
    pub fn new(
        concrete: &'m InterventionModel<'c>,
        abstract_model: &'m InterventionModel<'a>,
        project: &'m [usize],
    ) -> Result<Self, QuotientError> {
        if concrete.twice_tolerance != abstract_model.twice_tolerance {
            return Err(QuotientError::DifferentTolerance);
        }
        let lifting = InterventionAbstraction::new(concrete, abstract_model, project)
            .map_err(QuotientError::Abstraction)?;
        // Equal tolerances make the abstraction's distortion check require equal values.
        for (action, (detailed, coarse)) in concrete
            .actions
            .iter()
            .zip(&abstract_model.actions)
            .enumerate()
        {
            if detailed.cost != coarse.cost {
                return Err(QuotientError::DifferentCost { action });
            }
            for (state, &target) in project.iter().enumerate() {
                for (answer, (concrete_mask, abstract_mask)) in detailed.transitions[state]
                    .into_iter()
                    .zip(coarse.transitions[target])
                    .enumerate()
                {
                    if InterventionAbstraction::project_mask(project, concrete_mask)
                        != abstract_mask
                    {
                        return Err(QuotientError::DifferentOutcomes {
                            action,
                            state,
                            answer: answer != 0,
                        });
                    }
                }
            }
        }
        Ok(Self(lifting))
    }

    /// Solve exactly on the quotient, returning a concrete plan or infeasibility
    /// at the given horizon and budget.
    pub fn solve(
        &self,
        initial: &[usize],
        max_actions: usize,
        budget: usize,
    ) -> Result<Option<InterventionSolution>, InterventionError> {
        self.0.solve(initial, max_actions, budget)
    }

    /// Return the concrete minimum worst-case cost over all finite plans.
    pub fn minimum_cost(&self, initial: &[usize]) -> Result<Option<u128>, InterventionError> {
        let belief = self.0.concrete.belief(initial)?;
        let projected = InterventionAbstraction::project_mask(self.0.project, belief);
        let certificate = self.0.abstract_model.minimum_cost_certificate();
        Ok(certificate.beliefs[usize::from(projected)].map(|label| label.cost))
    }
}

impl<'m, 'a, 'c> InterventionAbstraction<'m, 'a, 'c> {
    pub fn new(
        concrete: &'m InterventionModel<'c>,
        abstract_model: &'m InterventionModel<'a>,
        project: &'m [usize],
    ) -> Result<Self, AbstractionError> {
        if project.len() != concrete.values.len()
            || project
                .iter()
                .any(|&state| state >= abstract_model.values.len())
        {
            return Err(AbstractionError::StateMap);
        }
        if concrete.actions.len() != abstract_model.actions.len() {
            return Err(AbstractionError::ActionCount);
        }
        for (state, &target) in project.iter().enumerate() {
            let difference = &concrete.values[state] - &abstract_model.values[target];
            let disturbance = difference.magnitude() * 2_u8;
            if abstract_model.twice_tolerance + BigInt::from(disturbance)
                > *concrete.twice_tolerance
            {
                return Err(AbstractionError::Tolerance { state });
            }
        }
        for (action, (detailed, coarse)) in concrete
            .actions
            .iter()
            .zip(&abstract_model.actions)
            .enumerate()
        {
            if detailed.cost > coarse.cost {
                return Err(AbstractionError::ActionCost { action });
            }
            for (state, &target) in project.iter().enumerate() {
                let abstract_masks = coarse.transitions[target];
                if abstract_masks == [0, 0] {
                    continue;
                }
                let concrete_masks = detailed.transitions[state];
                if concrete_masks == [0, 0] {
                    return Err(AbstractionError::Forbidden { action, state });
                }
                for (answer, (concrete_mask, abstract_mask)) in
                    concrete_masks.into_iter().zip(abstract_masks).enumerate()
                {
                    if Self::project_mask(project, concrete_mask) & !abstract_mask != 0 {
                        return Err(AbstractionError::MissingOutcome {
                            action,
                            state,
                            answer: answer != 0,
                        });
                    }
                }
            }
        }
        Ok(Self {
            concrete,
            abstract_model,
            project,
        })
    }

    /// Solve on the projected initial belief and replay the resulting plan on
    /// the concrete belief. The returned cost is the concrete worst-case cost.
    pub fn solve(
        &self,
        initial: &[usize],
        max_actions: usize,
        budget: usize,
    ) -> Result<Option<InterventionSolution>, InterventionError> {
        let belief = self.concrete.bounded_belief(initial, max_actions)?;
        let projected = Self::project_mask(self.project, belief);
        let Some(solution) = self
            .abstract_model
            .solve_belief(projected, max_actions, budget)
        else {
            return Ok(None);
        };
        // A dropped branch was possible in the abstraction only.
        let plan = self
            .concrete
            .restrict_plan(belief, &solution.plan)
            .expect("checked abstraction covers every concrete branch");
        let cost = self
            .concrete
            .replay(belief, max_actions, &plan)
            .expect("checked abstraction preserves plan validity and budget");
        debug_assert!(cost <= solution.cost);
        Ok(Some(InterventionSolution { cost, plan }))
    }

    fn project_mask(project: &[usize], mask: u16) -> u16 {
        project
            .iter()
            .enumerate()
            .filter(|(state, _)| mask & (1 << state) != 0)
            .fold(0, |image, (_, target)| image | (1 << target))
    }
}

pub struct InterventionModel<'a> {
    values: &'a [BigInt],
    actions: Vec<Action>,
    twice_tolerance: &'a BigInt,
}

/// The coarsest intervention quotient preserving exact state values.
pub struct ComputedInterventionQuotient<'a> {
    project: Vec<usize>,
    values: Vec<BigInt>,
    actions: Vec<Action>,
    twice_tolerance: &'a BigInt,
}

impl ComputedInterventionQuotient<'_> {
    pub fn projection(&self) -> &[usize] {
        &self.project
    }

    pub fn model(&self) -> InterventionModel<'_> {
        InterventionModel {
            values: &self.values,
            actions: self.actions.clone(),
            twice_tolerance: self.twice_tolerance,
        }
    }
}

/// Why two states first separate in value-preserving partition refinement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterventionDistinction {
    Value,
    Outcome {
        round: usize,
        action: usize,
        answer: bool,
        /// Block index in the preceding round, numbered by first occurrence.
        successor_block: usize,
        /// The first state reaches this block if true, the second if false.
        from_first: bool,
    },
}

// Assign blocks in first-occurrence order so an unchanged vector detects
// stabilization even when an earlier round split a nonconsecutive block.
fn classify_states<T: PartialEq>(signatures: impl Iterator<Item = T>) -> (Vec<usize>, Vec<usize>) {
    let mut labels = Vec::new();
    let mut representatives = Vec::new();
    let classes = signatures
        .enumerate()
        .map(|(state, signature)| {
            if let Some(class) = labels.iter().position(|label| *label == signature) {
                class
            } else {
                let class = labels.len();
                labels.push(signature);
                representatives.push(state);
                class
            }
        })
        .collect();
    (classes, representatives)
}

impl<'a> InterventionModel<'a> {
    fn refine_partition(&self, project: &[usize]) -> (Vec<usize>, Vec<usize>) {
        classify_states(project.iter().enumerate().map(|(state, &class)| {
            let supports: Vec<_> = self
                .actions
                .iter()
                .map(|action| {
                    action.transitions[state]
                        .map(|mask| InterventionAbstraction::project_mask(project, mask))
                })
                .collect();
            (class, supports)
        }))
    }

    /// Find the earliest refinement split. Equal states in the final quotient
    /// have no distinction under the declared actions, answers, and values.
    pub fn distinguish_states(
        &self,
        first: usize,
        second: usize,
    ) -> Result<Option<InterventionDistinction>, InterventionError> {
        self.belief(&[first, second])?;
        let (mut project, _) = classify_states(self.values.iter());
        if project[first] != project[second] {
            return Ok(Some(InterventionDistinction::Value));
        }
        for round in 1..self.values.len() {
            let (refined, _) = self.refine_partition(&project);
            if refined == project {
                return Ok(None);
            }
            if refined[first] != refined[second] {
                for (action, model) in self.actions.iter().enumerate() {
                    for answer in [false, true] {
                        let slot = usize::from(answer);
                        let left = InterventionAbstraction::project_mask(
                            &project,
                            model.transitions[first][slot],
                        );
                        let right = InterventionAbstraction::project_mask(
                            &project,
                            model.transitions[second][slot],
                        );
                        let difference = left ^ right;
                        if difference != 0 {
                            let successor_block = difference.trailing_zeros() as usize;
                            return Ok(Some(InterventionDistinction::Outcome {
                                round,
                                action,
                                answer,
                                successor_block,
                                from_first: left & (1 << successor_block) != 0,
                            }));
                        }
                    }
                }
                unreachable!("a split of equal prior blocks changes at least one signature");
            }
            project = refined;
        }
        Ok(None)
    }

    /// Replay a claimed distinguishing split, accepting any actual mismatch
    /// at the first separating round.
    pub fn verify_distinction(
        &self,
        first: usize,
        second: usize,
        distinction: InterventionDistinction,
    ) -> Result<bool, InterventionError> {
        self.belief(&[first, second])?;
        let InterventionDistinction::Outcome {
            round,
            action,
            answer,
            successor_block,
            from_first,
        } = distinction
        else {
            return Ok(self.values[first] != self.values[second]);
        };
        let Some(model) = self.actions.get(action) else {
            return Ok(false);
        };
        if round == 0 || round >= self.values.len() || successor_block >= self.values.len() {
            return Ok(false);
        }
        let (mut project, _) = classify_states(self.values.iter());
        for _ in 1..round {
            project = self.refine_partition(&project).0;
        }
        if project[first] != project[second] {
            return Ok(false);
        }
        let bit = 1 << successor_block;
        let reaches = |state: usize| {
            InterventionAbstraction::project_mask(
                &project,
                model.transitions[state][usize::from(answer)],
            ) & bit
                != 0
        };
        Ok(reaches(first) == from_first && reaches(second) != from_first)
    }

    /// Start with equal values and repeatedly split by projected successor sets
    /// for each action and answer. Validate or use the result with InterventionQuotient.
    pub fn coarsest_quotient(&self) -> ComputedInterventionQuotient<'a> {
        let (mut project, _) = classify_states(self.values.iter());
        let representatives = loop {
            let (refined, reps) = self.refine_partition(&project);
            if refined == project {
                break reps;
            }
            project = refined;
        };
        let values = representatives
            .iter()
            .map(|&state| self.values[state].clone())
            .collect();
        let actions = self
            .actions
            .iter()
            .map(|action| Action {
                cost: action.cost,
                transitions: representatives
                    .iter()
                    .map(|&state| {
                        action.transitions[state]
                            .map(|mask| InterventionAbstraction::project_mask(&project, mask))
                    })
                    .collect(),
            })
            .collect();
        ComputedInterventionQuotient {
            project,
            values,
            actions,
            twice_tolerance: self.twice_tolerance,
        }
    }

    pub fn new(
        values: &'a [BigInt],
        actions: &[Intervention],
        twice_tolerance: &'a BigInt,
    ) -> Result<Self, InterventionError> {
        Self::compile(
            values,
            twice_tolerance,
            actions
                .iter()
                .map(|action| (action.cost, action.transitions.iter().map(Option::as_slice))),
        )
    }

    /// Plan against every successor in the declared support, without assigning probabilities.
    pub fn with_supports(
        values: &'a [BigInt],
        actions: &[SupportedIntervention],
        twice_tolerance: &'a BigInt,
    ) -> Result<Self, InterventionError> {
        Self::compile(
            values,
            twice_tolerance,
            actions
                .iter()
                .map(|action| (action.cost, action.transitions.iter().map(Vec::as_slice))),
        )
    }

    fn compile<'t>(
        values: &'a [BigInt],
        twice_tolerance: &'a BigInt,
        actions: impl ExactSizeIterator<Item = (usize, impl ExactSizeIterator<Item = &'t [Transition]>)>,
    ) -> Result<Self, InterventionError> {
        if !(1..=12).contains(&values.len()) || actions.len() > 16 {
            return Err(InterventionError::InvalidModel);
        }
        let actions = actions
            .map(|(cost, transitions)| {
                if transitions.len() != values.len() {
                    return Err(InterventionError::InvalidModel);
                }
                let transitions = transitions
                    .map(|support| {
                        let mut masks = [0; 2];
                        for step in support {
                            if step.successor >= values.len() {
                                return Err(InterventionError::InvalidModel);
                            }
                            masks[usize::from(step.answer)] |= 1 << step.successor;
                        }
                        Ok(masks)
                    })
                    .collect::<Result<_, _>>()?;
                Ok(Action { cost, transitions })
            })
            .collect::<Result<_, _>>()?;
        if *twice_tolerance < BigInt::ZERO {
            return Err(InterventionError::NegativeTolerance);
        }
        Ok(Self {
            values,
            actions,
            twice_tolerance,
        })
    }

    /// Minimize worst-case cost among plans fitting both bounds. A leaf estimates
    /// the value of the current state, in doubled units.
    pub fn solve(
        &self,
        initial: &[usize],
        max_actions: usize,
        budget: usize,
    ) -> Result<Option<InterventionSolution>, InterventionError> {
        let belief = self.bounded_belief(initial, max_actions)?;
        Ok(self.solve_belief(belief, max_actions, budget))
    }

    fn solve_belief(
        &self,
        belief: u16,
        max_actions: usize,
        budget: usize,
    ) -> Option<InterventionSolution> {
        let mut search = Search {
            model: self,
            budget,
            choices: HashMap::new(),
        };
        search
            .solve(belief, max_actions)
            .map(|choice| InterventionSolution {
                cost: choice.cost,
                plan: search.plan(belief, max_actions, choice),
            })
    }

    /// Treat action costs as upper bounds on elapsed ticks and plan within
    /// the supplied observable-error enclosure, including its validity horizon.
    pub fn solve_within_window(
        &self,
        initial: &[usize],
        max_actions: usize,
        window: CorrectionWindow<'_>,
    ) -> Result<InterventionWindowPlan, InterventionWindowError> {
        let belief = self
            .bounded_belief(initial, max_actions)
            .map_err(InterventionWindowError::Planning)?;
        let Some(last_tick) = window
            .last_tick()
            .map_err(|_| InterventionWindowError::NegativeEnclosure)?
        else {
            return Ok(InterventionWindowPlan::MarginExhaustedAtStart);
        };
        Ok(match self.solve_belief(belief, max_actions, last_tick) {
            Some(solution) => InterventionWindowPlan::Feasible {
                last_tick,
                solution,
            },
            None => InterventionWindowPlan::NoPlanWithinWindow { last_tick },
        })
    }

    /// Independently replay a candidate and check its elapsed-time bound
    /// against the supplied correction window.
    pub fn verify_within_window(
        &self,
        initial: &[usize],
        max_actions: usize,
        window: CorrectionWindow<'_>,
        solution: &InterventionSolution,
    ) -> Result<bool, InterventionWindowError> {
        let belief = self
            .bounded_belief(initial, max_actions)
            .map_err(InterventionWindowError::Planning)?;
        let last_tick = window
            .last_tick()
            .map_err(|_| InterventionWindowError::NegativeEnclosure)?;
        Ok(last_tick.is_some_and(|deadline| {
            solution.cost <= deadline
                && self.replay(belief, max_actions, &solution.plan) == Some(solution.cost)
        }))
    }

    /// Replay the supplied plan on every reachable branch and check its score and bounds.
    pub fn verify(
        &self,
        initial: &[usize],
        max_actions: usize,
        budget: usize,
        solution: &InterventionSolution,
    ) -> Result<bool, InterventionError> {
        let belief = self.bounded_belief(initial, max_actions)?;
        Ok(self
            .replay(belief, max_actions, &solution.plan)
            .is_some_and(|cost| cost == solution.cost && cost <= budget))
    }

    /// Decide whether any finite plan exists, disregarding costs. A refusal
    /// also rules out every finite plan subject to additional cost bounds.
    pub fn unbounded(&self, initial: &[usize]) -> Result<UnboundedIntervention, InterventionError> {
        let initial = self.belief(initial)?;
        let size = 1 << self.values.len();
        let mut rank = vec![None; size];
        let mut predecessors = vec![Vec::new(); size];
        let mut pending = Vec::new();
        let mut queue = VecDeque::new();
        for belief in 1..size as u16 {
            if self.leaf_fits(belief) {
                rank[usize::from(belief)] = Some(0);
                queue.push_back(belief);
                continue;
            }
            for action in &self.actions {
                let Some(children) = self.successors(belief, action) else {
                    continue;
                };
                let index = pending.len();
                let reachable = children.into_iter().filter(|&b| b != 0);
                pending.push((belief, reachable.clone().count()));
                for child in reachable {
                    predecessors[usize::from(child)].push(index);
                }
            }
        }

        // FIFO visits established ranks in increasing order. The last child
        // processed for an action has the largest required rank.
        while let Some(child) = queue.pop_front() {
            let next_rank = rank[usize::from(child)].expect("enqueued belief has a rank") + 1;
            for &index in &predecessors[usize::from(child)] {
                let (parent, remaining) = &mut pending[index];
                *remaining -= 1;
                if *remaining == 0 && rank[usize::from(*parent)].is_none() {
                    rank[usize::from(*parent)] = Some(next_rank);
                    queue.push_back(*parent);
                }
            }
        }
        Ok(match rank[usize::from(initial)] {
            Some(max_actions) => UnboundedIntervention::Reachable { max_actions },
            None => UnboundedIntervention::Refused(InterventionRefusal {
                beliefs: (1..size as u16)
                    .filter(|&b| rank[usize::from(b)].is_none())
                    .collect(),
            }),
        })
    }

    /// Replay a closed refusal against the model. The checker does not need
    /// solver ranks or a time or cost bound.
    pub fn verify_refusal(
        &self,
        initial: &[usize],
        refusal: &InterventionRefusal,
    ) -> Result<bool, InterventionError> {
        let initial = self.belief(initial)?;
        let mut losing = vec![false; 1 << self.values.len()];
        for &belief in &refusal.beliefs {
            if belief == 0 || usize::from(belief) >= losing.len() || self.leaf_fits(belief) {
                return Ok(false);
            }
            losing[usize::from(belief)] = true;
        }
        Ok(losing[usize::from(initial)]
            && refusal.beliefs.iter().all(|&belief| {
                self.actions.iter().all(|action| {
                    self.successors(belief, action).is_none_or(|children| {
                        children.into_iter().any(|child| losing[usize::from(child)])
                    })
                })
            }))
    }

    /// Compute a minimum worst-case cost certificate for every nonempty belief.
    /// Costs use u128 so finite optima beyond the bounded solver's usize
    /// budget can still be represented.
    pub fn minimum_cost_certificate(&self) -> InterventionCostCertificate {
        let size = 1 << self.values.len();
        let mut beliefs = vec![None; size];
        let mut predecessors = vec![Vec::new(); size];
        let mut pending = Vec::new();
        let mut queue = BinaryHeap::new();
        for belief in 1..size as u16 {
            if self.leaf_fits(belief) {
                queue.push(Reverse((0_u128, belief, None)));
                continue;
            }
            for (action_index, action) in self.actions.iter().enumerate() {
                let Some(children) = self.successors(belief, action) else {
                    continue;
                };
                let index = pending.len();
                let reachable = children.into_iter().filter(|&child| child != 0);
                pending.push((belief, action_index, reachable.clone().count()));
                for child in reachable {
                    predecessors[usize::from(child)].push(index);
                }
            }
        }
        let mut rank = 0;
        while let Some(Reverse((cost, belief, action))) = queue.pop() {
            let slot = &mut beliefs[usize::from(belief)];
            if slot.is_some() {
                continue;
            }
            *slot = Some(InterventionCostLabel { cost, rank, action });
            rank += 1;
            // Nonnegative action costs keep settlement costs nondecreasing.
            // The last child settled has the maximum cost for this action.
            for &index in &predecessors[usize::from(belief)] {
                let (parent, action, remaining) = &mut pending[index];
                *remaining -= 1;
                if *remaining == 0 && beliefs[usize::from(*parent)].is_none() {
                    queue.push(Reverse((
                        cost + self.actions[*action].cost as u128,
                        *parent,
                        Some(*action),
                    )));
                }
            }
        }
        InterventionCostCertificate { beliefs }
    }

    /// Check optimal costs and finite realizability without rerunning the search.
    pub fn verify_cost_certificate(&self, certificate: &InterventionCostCertificate) -> bool {
        let size = 1 << self.values.len();
        let labels = &certificate.beliefs;
        if labels.len() != size || labels[0].is_some() {
            return false;
        }
        for belief in 1..size as u16 {
            let label = labels[usize::from(belief)];
            if self.leaf_fits(belief) {
                if !label.is_some_and(|entry| entry.cost == 0 && entry.action.is_none()) {
                    return false;
                }
                continue;
            }
            let mut witnessed = label.is_none();
            for (index, action) in self.actions.iter().enumerate() {
                let Some(children) = self.successors(belief, action) else {
                    continue;
                };
                let children = children.into_iter().filter(|&child| child != 0);
                let mut worst = 0;
                let mut descending = true;
                let mut all_finite = true;
                for child in children {
                    let Some(entry) = labels[usize::from(child)] else {
                        all_finite = false;
                        break;
                    };
                    worst = worst.max(entry.cost);
                    descending &= label.is_some_and(|parent| entry.rank < parent.rank);
                }
                if !all_finite {
                    continue;
                }
                let Some(label) = label else { return false };
                if let Some(candidate) = worst.checked_add(action.cost as u128) {
                    if label.cost > candidate {
                        return false;
                    }
                    witnessed |=
                        label.action == Some(index) && label.cost == candidate && descending;
                }
            }
            if !witnessed {
                return false;
            }
        }
        true
    }

    /// Read the label for the supplied initial belief. Verify a certificate
    /// from another source before relying on its labels.
    pub fn cost_label(
        &self,
        initial: &[usize],
        certificate: &InterventionCostCertificate,
    ) -> Result<Option<InterventionCostLabel>, InterventionError> {
        let belief = self.belief(initial)?;
        if certificate.beliefs.len() != 1 << self.values.len() {
            return Err(InterventionError::InvalidModel);
        }
        Ok(certificate.beliefs[usize::from(belief)])
    }

    fn bounded_belief(
        &self,
        states: &[usize],
        max_actions: usize,
    ) -> Result<u16, InterventionError> {
        if max_actions > 64 {
            return Err(InterventionError::HorizonLimit);
        }
        self.belief(states)
    }

    fn belief(&self, states: &[usize]) -> Result<u16, InterventionError> {
        if states.is_empty() || states.iter().any(|&state| state >= self.values.len()) {
            return Err(InterventionError::InvalidBelief);
        }
        Ok(states.iter().fold(0, |mask, &state| mask | (1 << state)))
    }

    fn leaf_fits(&self, belief: u16) -> bool {
        let (lo, hi) = self.extrema(belief);
        hi - lo <= *self.twice_tolerance
    }

    fn successors(&self, belief: u16, action: &Action) -> Option<[u16; 2]> {
        let mut children = [0; 2];
        for (state, &[no, yes]) in action.transitions.iter().enumerate() {
            if belief & (1 << state) != 0 {
                if no == 0 && yes == 0 {
                    return None;
                }
                children[0] |= no;
                children[1] |= yes;
            }
        }
        Some(children)
    }

    fn extrema(&self, belief: u16) -> (&BigInt, &BigInt) {
        let first = &self.values[belief.trailing_zeros() as usize];
        self.values
            .iter()
            .enumerate()
            .filter(|(index, _)| belief & (1 << index) != 0)
            .fold((first, first), |(lo, hi), (_, value)| {
                (lo.min(value), hi.max(value))
            })
    }

    fn replay(&self, belief: u16, remaining: usize, plan: &InterventionPlan) -> Option<usize> {
        match plan {
            InterventionPlan::Answer(answer) => {
                let (lo, hi) = self.extrema(belief);
                (hi * 2_u8 - answer <= *self.twice_tolerance
                    && answer - lo * 2_u8 <= *self.twice_tolerance)
                    .then_some(0)
            }
            InterventionPlan::Act { action, no, yes } => {
                let rest = remaining.checked_sub(1)?;
                let action = self.actions.get(*action)?;
                let children = self.successors(belief, action)?;
                let mut worst = 0;
                for (child, subtree) in children.into_iter().zip([no, yes]) {
                    let cost = match (child, subtree) {
                        (0, None) => 0,
                        (mask, Some(tree)) if mask != 0 => self.replay(mask, rest, tree)?,
                        _ => return None,
                    };
                    worst = worst.max(cost);
                }
                action.cost.checked_add(worst)
            }
        }
    }

    fn restrict_plan(&self, belief: u16, plan: &InterventionPlan) -> Option<InterventionPlan> {
        match plan {
            InterventionPlan::Answer(answer) => Some(InterventionPlan::Answer(answer.clone())),
            InterventionPlan::Act { action, no, yes } => {
                let [no_belief, yes_belief] =
                    self.successors(belief, self.actions.get(*action)?)?;
                let branch = |mask, child: &Option<Box<InterventionPlan>>| {
                    if mask == 0 {
                        Some(None)
                    } else {
                        let tree = self.restrict_plan(mask, child.as_deref()?)?;
                        Some(Some(Box::new(tree)))
                    }
                };
                Some(InterventionPlan::Act {
                    action: *action,
                    no: branch(no_belief, no)?,
                    yes: branch(yes_belief, yes)?,
                })
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Choice {
    cost: usize,
    action: Option<(usize, [u16; 2])>,
}

struct Search<'a, 'm> {
    model: &'m InterventionModel<'a>,
    budget: usize,
    choices: HashMap<(u16, usize), Option<Choice>>,
}

impl Search<'_, '_> {
    fn solve(&mut self, belief: u16, remaining: usize) -> Option<Choice> {
        if let Some(choice) = self.choices.get(&(belief, remaining)) {
            return *choice;
        }
        let mut best = None;
        if self.model.leaf_fits(belief) {
            best = Some(Choice {
                cost: 0,
                action: None,
            });
        } else if remaining > 0 {
            for (index, action) in self.model.actions.iter().enumerate() {
                let Some(children) = self.model.successors(belief, action) else {
                    continue;
                };
                let worst = children.iter().copied().filter(|&mask| mask != 0).try_fold(
                    0,
                    |worst, mask| {
                        self.solve(mask, remaining - 1)
                            .map(|choice| worst.max(choice.cost))
                    },
                );
                let Some(cost) = worst.and_then(|worst| action.cost.checked_add(worst)) else {
                    continue;
                };
                if cost <= self.budget && best.is_none_or(|previous: Choice| cost < previous.cost) {
                    best = Some(Choice {
                        cost,
                        action: Some((index, children)),
                    });
                }
            }
        }
        self.choices.insert((belief, remaining), best);
        best
    }

    fn plan(&self, belief: u16, remaining: usize, choice: Choice) -> InterventionPlan {
        if let Some((action, [no, yes])) = choice.action {
            let branch = |mask| {
                (mask != 0).then(|| {
                    let choice =
                        self.choices[&(mask, remaining - 1)].expect("chosen child is feasible");
                    Box::new(self.plan(mask, remaining - 1, choice))
                })
            };
            InterventionPlan::Act {
                action,
                no: branch(no),
                yes: branch(yes),
            }
        } else {
            let (lo, hi) = self.model.extrema(belief);
            InterventionPlan::Answer(lo + hi)
        }
    }
}
