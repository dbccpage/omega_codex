//! Three-phase engine: proposal, evaluation, authorization. Independent
//! reimplementation of `../code/engine.py`, on the shared kernel
//! `omega_wdp::primitives` (events, regime, replay, separability).
//!
//! Evaluation never mutates the declared base and returns an `EvalResult`; it
//! emits no partial-Decide grade and runs no ledger/gate/custody/claim schema.
//! Authorization is a recorded `License` on a successful apply, not an
//! object-language event. A denied license returns `None` and writes nothing.
//! Tied classes are retained. No auto-apply, no tie selection, no endogenous
//! demand generator.

use crate::candidates::{delta_events, min_responses, mu1, mu2, Bounds, Delta, Measure};
use crate::iso::quotient_classes;
use omega_wdp::primitives::admission::step;
use omega_wdp::primitives::certification::certifies;
use omega_wdp::primitives::event::Event;
use omega_wdp::primitives::mark::Pair;
use omega_wdp::primitives::reading::{READING_F, READING_L};
use omega_wdp::primitives::regime::Regime;
use omega_wdp::primitives::replay::replay;
use omega_wdp::primitives::separability::{collapsed_pairs, separable};
use omega_wdp::primitives::token::Token;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Proposal,
    Evaluation,
    Authorization,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeStatus {
    Open,
    Separated,
    Refused,
    Bound,
}

/// A metatheoretic authorization record. Not an object-language event. A
/// negative `target_class` is a refusal; a non-negative index is not a selector
/// among tied classes — the child's own proposed delta is applied.
#[derive(Clone, Debug)]
pub struct License {
    pub granted: bool,
    pub granter: String,
    pub scope: String,
    pub target_class: i64,
}

/// An untrusted offering (LLM or human). Recording it never changes the regime.
#[derive(Clone, Debug)]
pub struct Proposal {
    pub kind: String,
    pub payload: String,
    pub delta: Option<Delta>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EvalResult {
    pub measure: Measure,
    pub cost: Option<(usize, usize)>,
    pub classes: Vec<Vec<Delta>>,
    pub unsatisfied: Vec<Pair>,
    pub note: String,
    /// The bounds `evaluate` ran under, so `apply_authorized` can re-run it.
    pub bounds: Option<Bounds>,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub history: Vec<Event>,
    pub regime: Regime,
    pub requirement: Option<Pair>,
    pub proposals: Vec<Proposal>,
    pub eval_result: Option<EvalResult>,
    pub license: Option<License>,
    pub status: NodeStatus,
    pub children: Vec<Node>,
}

impl Node {
    /// The node's history replays to its recorded regime.
    pub fn certified(&self) -> bool {
        certifies(&self.history, &self.regime)
    }
}

fn base_node(history: Vec<Event>, requirement: Option<Pair>) -> Result<Node, String> {
    let regime = replay(&history).map_err(|e| e.to_string())?;
    Ok(Node {
        history,
        regime,
        requirement,
        proposals: Vec::new(),
        eval_result: None,
        license: None,
        status: NodeStatus::Open,
        children: Vec::new(),
    })
}

/// Reading L genesis node: the kernel's reading-L history; the requirement is
/// its target, the `(0, 1)` pair.
pub fn genesis_l_node() -> Node {
    base_node(READING_L.genesis.clone(), Some(READING_L.target)).expect("genesis L replays")
}

/// Reading F genesis node: the kernel's reading-F history; the requirement is
/// its target, the `(1, 2)` pair.
pub fn genesis_f_node() -> Node {
    base_node(READING_F.genesis.clone(), Some(READING_F.target)).expect("genesis F replays")
}

/// Pure evaluation: returns a copy with an `EvalResult`; the regime is unchanged.
/// Emits no Tie/UniqueClass/UniqueDelta/None and runs no other subsystem.
pub fn evaluate(node: &Node, measure: Measure, bounds: Bounds) -> Result<Node, String> {
    let mut out = node.clone();
    let req = match node.requirement {
        None => {
            out.eval_result = Some(EvalResult {
                measure,
                cost: None,
                classes: Vec::new(),
                unsatisfied: Vec::new(),
                note: "no requirement".into(),
                bounds: Some(bounds),
            });
            return Ok(out);
        }
        Some(r) => r,
    };
    let base = &node.regime;
    let minima = match min_responses(base, req, measure, bounds) {
        None => {
            out.eval_result = Some(EvalResult {
                measure,
                cost: None,
                classes: Vec::new(),
                unsatisfied: collapsed_pairs(base),
                note: "no valid response in grammar".into(),
                bounds: Some(bounds),
            });
            out.status = NodeStatus::Refused;
            return Ok(out);
        }
        Some(m) => m,
    };
    let classes = quotient_classes(base, req, &minima)?;
    let first = &minima[0];
    let cost = (mu1(first), mu2(first).1);
    out.eval_result = Some(EvalResult {
        measure,
        cost: Some(cost),
        classes,
        unsatisfied: collapsed_pairs(base),
        note: "minima retained".into(),
        bounds: Some(bounds),
    });
    Ok(out)
}

/// One child per retained evaluation class. Children stay at the parent regime;
/// each carries the class representative delta as a proposal until licensed.
pub fn attach_branches(node: &Node) -> Result<Node, String> {
    let er = node
        .eval_result
        .as_ref()
        .ok_or("evaluation required before branching")?;
    let mut children: Vec<Node> = Vec::new();
    for (idx, cls) in er.classes.iter().enumerate() {
        let mut child = node.clone();
        child.proposals.push(Proposal {
            kind: "enumerated_delta".into(),
            payload: format!("class_{idx}"),
            delta: Some(cls[0].clone()),
        });
        child.eval_result = node.eval_result.clone();
        child.license = None;
        child.status = NodeStatus::Open;
        child.children = Vec::new();
        children.push(child);
    }
    let mut out = node.clone();
    out.children = children;
    Ok(out)
}

/// Apply the child's proposed delta only if the license grants it. Returns
/// `None` when unauthorized, when the granter or scope is blank, when
/// `target_class` is not an index into the evaluated classes, when no delta is
/// proposed or the delta is in no evaluated class, when the node's regime is not
/// the replay of its history, when `node.eval_result` is not what `evaluate`
/// returns for this node under its recorded measure and bounds, or when the
/// delta does not replay. A unique class is still a proposal — it is never
/// auto-applied. Mirrors `alpha_engine/engine.py`.
pub fn apply_authorized(node: &Node, license: &License) -> Option<Node> {
    if !license.granted || license.granter.trim().is_empty() || license.scope.trim().is_empty() {
        return None;
    }
    let prop = node.proposals.last()?;
    let delta = prop.delta.as_ref()?;
    let req = node.requirement?;
    let er = node.eval_result.as_ref()?;
    let bounds = er.bounds?;
    if license.target_class < 0 || license.target_class as usize >= er.classes.len() {
        return None;
    }
    if !er.classes.iter().any(|cls| cls.contains(delta)) {
        return None;
    }
    if !certifies(&node.history, &node.regime) {
        return None;
    }
    let mut bare = node.clone();
    bare.proposals = Vec::new();
    bare.eval_result = None;
    bare.license = None;
    bare.status = NodeStatus::Open;
    bare.children = Vec::new();
    let fresh = evaluate(&bare, er.measure, bounds).ok()?;
    if fresh.eval_result.as_ref() != Some(er) {
        return None;
    }
    let mut events: Vec<Event> = node.history.clone();
    // The delta's events are computed against the regime they extend, which
    // includes the imposed requirement (an imposition adds no datum or form).
    if !node.regime.reqs().contains(&req) {
        events.push(Event::Impose(req));
    }
    events.extend(delta_events(&node.regime, delta));
    let new_reg = replay(&events).ok()?;
    if !certifies(&events, &new_reg) {
        return None;
    }
    let sep = separable(&new_reg, req.i, req.j);
    let leftover = collapsed_pairs(&new_reg);
    let status = if sep && leftover.is_empty() {
        NodeStatus::Separated
    } else {
        NodeStatus::Open
    };
    Some(Node {
        history: events,
        regime: new_reg,
        requirement: Some(req),
        proposals: node.proposals.clone(),
        eval_result: node.eval_result.clone(),
        license: Some(license.clone()),
        status,
        children: Vec::new(),
    })
}

/// LLM-or-human text occupies the proposal slot only; the regime is unchanged.
pub fn propose_untrusted(node: &Node, text: &str) -> Node {
    let mut out = node.clone();
    out.proposals.push(Proposal {
        kind: "untrusted_text".into(),
        payload: text.into(),
        delta: None,
    });
    out
}

/// Declared pair-separation closure. Not an endogenous generator. `supply`
/// enabled is refused here so a caller cannot pretend a `Supply` happened.
pub fn closure_pairs(regime: &Regime, supply_enabled: bool) -> Result<Vec<Pair>, String> {
    if supply_enabled {
        return Err("external supply is a separate policy; this function does not supply".into());
    }
    Ok(collapsed_pairs(regime))
}

/// Presentation: append a `Supply`; the regime is unchanged.
pub fn record_supply(node: &Node, token: &str) -> Result<Node, String> {
    let mut out = node.clone();
    let event = Event::Supply(Token::new(token));
    out.regime = step(&node.regime, &event).map_err(|e| e.to_string())?;
    out.history.push(event);
    Ok(out)
}
